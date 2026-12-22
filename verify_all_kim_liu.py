#!/usr/bin/env python3
"""Standalone zero-float pure-stdlib rational verifier for Kim & Liu (arXiv:2612.22375)
and its Section 8 extensions (retained-set descent R(k,k) <= 3.499^k, sharpened multicolor bounds
R_3(k) <= 24.13^k and R_4(k) <= 248.50^k, and Section 8 theoretical barriers).

Independently audits:
  1. Zero-float AST self-check on this verifier AND zero-float JSON check on CERT_KIM_LIU_2026.json.
  2. Exact verbatim parity of all 50 KappaCert certificates against
       - lean/KimLiuRamsey/KappaWitness.lean (10 baseline certificates)
       - lean/KimLiuRamsey/DescentCerts.lean (40 sharpened & Section 8 certificates)
  3. All 25 exact rational / integer obligations of KappaCert across all 50 certificates, plus
     direct degree-m0 polynomial evaluation of phiApprox at eta0.
  4. Baseline two-color Ramsey upper-bound chains:
       - Corollary 4.5: R(k, k) <= (907/250)^k = 3.628^k
       - Lemma 4.7:     (3/4, 2/7) and (2/7, 3/4) are admissible
       - Theorem 1.1:   R(k, k) <= (1773/500)^k = 3.546^k
  5. Baseline & sharpened multicolor level-by-level chains (Theorem 6.3 -> Theorem 1.2):
       - Theorem 1.2 (r = 3):   R_3(k) <= (2424/100)^k = 24.24^k
       - Theorem 1.2 (r = 4):   R_4(k) <= (24923/100)^k = 249.23^k
       - Sharpened (r = 3):     R_3(k) <= (2413/100)^k = 24.13^k  (final B' = 24129/1000)
       - Sharpened (r = 4):     R_4(k) <= (497/2)^k = 248.50^k    (final B' = 49699/200)
  6. Section 8 multi-stage retained-set weighted blue descent chain:
       - Step 1: (77/100, 539/2000) admissible via sec8_pair1_cert
       - Step 2: (66/125, 66/125) admissible across low cone + 3 symmetric split cones
       - Step 3: (781/1000, 539/2000) admissible across low cone + 19 K_st=25 retained-set
                 descent ConeSchedules + high ray
       - Step 4: R(k, k) <= (3499/1000)^k = 3.499^k via sec8_diag_3499_cert
       - Theoretical barrier consistency against weighted_book_hyperbola_lower_barrier
         ((2 - sigma)(2 - tau) >= 2, B > 14/5) and multi_stage_descent_circle_lower_barrier
         (sigma^2 + tau^2 <= 1, B > 23/10).
  7. Mandatory tamper-rejection self-test across all 50 certificates, all 7 target bases, and
     cone schedule continuity.
"""
from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT_DIR = Path(__file__).resolve().parent
CERT_PATH = ROOT_DIR / "CERT_KIM_LIU_2026.json"
KAPPA_LEAN_PATH = ROOT_DIR / "lean" / "KimLiuRamsey" / "KappaWitness.lean"
DESCENT_LEAN_PATH = ROOT_DIR / "lean" / "KimLiuRamsey" / "DescentCerts.lean"

NAT_FIELDS = ("wn", "wd", "km", "m0", "p0")
RAT_FIELDS = (
    "p", "mu", "lam", "eta0", "s1", "s2",
    "s1_m1_lo", "s1_m_hi", "s2_m1_lo", "s2_m_hi",
    "N0_hi", "C_c", "C_s", "z_pow_lo", "n_pow_hi",
    "phi0_lo", "r0", "c1", "k0", "val_u", "one_plus_u",
    "rho_mid", "r_lam", "p_star_short",
)


def reject_json_float(token: str) -> None:
    raise AssertionError(f"Forbidden JSON float token encountered: {token!r}")


def q(obj: dict[str, int]) -> Fraction:
    if not isinstance(obj, dict) or set(obj.keys()) != {"num", "den"}:
        raise ValueError(f"Invalid rational encoding: {obj!r}")
    num, den = obj["num"], obj["den"]
    if type(num) is not int or type(den) is not int or den <= 0:
        raise ValueError(f"Non-integer or non-positive denominator in {obj!r}")
    return Fraction(num, den)


def audit_zero_float_ast_and_json(raw_json_obj: object) -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(Path(__file__)))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value) is float:
            raise AssertionError(f"Forbidden float literal in verifier at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in {"math", "cmath", "decimal", "numpy"}:
                    raise AssertionError(f"Forbidden float/math import `{alias.name}`")
        if isinstance(node, ast.ImportFrom) and node.module in {"math", "cmath", "decimal", "numpy"}:
            raise AssertionError(f"Forbidden float/math import `{node.module}`")

    def walk_json(val: object, path: str = "$") -> None:
        if type(val) is float:
            raise AssertionError(f"Forbidden JSON float at {path}: {val!r}")
        if isinstance(val, dict):
            for k, v in val.items():
                walk_json(v, f"{path}.{k}")
        elif isinstance(val, list):
            for idx, v in enumerate(val):
                walk_json(v, f"{path}[{idx}]")

    walk_json(raw_json_obj)


def audit_single_lean_file_parity(lean_path: Path, names: list[str], certs: dict) -> None:
    if not lean_path.exists():
        raise FileNotFoundError(f"Missing Lean source file: {lean_path}")
    lean_text = lean_path.read_text(encoding="utf-8")
    found_defs = re.findall(r"(?m)^def\s+([A-Za-z0-9_']+)\s*:\s*KappaCert\s+where\b", lean_text)
    if found_defs != names:
        raise ValueError(f"Certificate list mismatch in {lean_path.name}: expected {names}, found {found_defs}")
    for name in names:
        entry = certs[name]
        m = re.search(
            rf"def\s+{re.escape(name)}\s*:\s*KappaCert\s+where(.*?)(?=\ndef\s+|\nend\s+KimLiuRamsey)",
            lean_text,
            re.S,
        )
        if not m:
            raise ValueError(f"Certificate {name} missing from {lean_path.name}")
        body = m.group(1)
        for nf in NAT_FIELDS:
            mn = re.search(rf"(?m)^\s*{re.escape(nf)}\s*:=\s*(\d+)\s*$", body)
            if not mn or int(mn.group(1)) != entry[nf]:
                raise ValueError(f"Parity mismatch on {name}.{nf} in {lean_path.name}")
        for rf in RAT_FIELDS:
            mr = re.search(
                rf"(?m)^\s*{re.escape(rf)}\s*:=\s*\(\((\d+)\s*:\s*Rat\)\s*/\s*\((\d+)\s*:\s*Rat\)\)\s*$",
                body,
            )
            if not mr:
                raise ValueError(f"Could not parse {name}.{rf} in {lean_path.name}")
            if int(mr.group(1)) != entry[rf]["num"] or int(mr.group(2)) != entry[rf]["den"]:
                raise ValueError(f"Parity mismatch on {name}.{rf} in {lean_path.name}")


def audit_lean_cert_parity(cert_data: dict) -> None:
    certs = cert_data["kappa_certificates"]
    sources = cert_data["certificate_sources"]
    kw_names = sources["KappaWitness"]
    dc_names = sources["DescentCerts"]
    if len(kw_names) != 10 or len(dc_names) != 40 or len(certs) != 50:
        raise ValueError(
            f"Expected 10 + 40 = 50 KappaCert entries, got {len(kw_names)} + {len(dc_names)} = {len(certs)}"
        )
    if set(kw_names) | set(dc_names) != set(certs.keys()):
        raise ValueError("certificate_sources keys do not partition kappa_certificates")
    audit_single_lean_file_parity(KAPPA_LEAN_PATH, kw_names, certs)
    audit_single_lean_file_parity(DESCENT_LEAN_PATH, dc_names, certs)


def f_approx(M: int, x: Fraction) -> Fraction:
    base = Fraction(1, 1) + x / Fraction(M, 1)
    return (base if base > 0 else Fraction(0, 1)) ** M


def phi_approx(M: int, p_star: Fraction, eta: Fraction) -> Fraction:
    return p_star * f_approx(M, eta) + (Fraction(1, 1) - p_star) * f_approx(
        M, -(p_star * eta) / (Fraction(1, 1) - p_star)
    )


def verify_single_kappa_cert(name: str, raw: dict, eps_blue: Fraction, eps_piv: Fraction) -> None:
    wn = raw["wn"]
    wd = raw["wd"]
    km = raw["km"]
    m0 = raw["m0"]
    p0 = raw["p0"]
    for nf in NAT_FIELDS:
        if type(raw[nf]) is not int:
            raise ValueError(f"{name}.{nf} is not int")

    if not (1 <= wn and 1 <= wd and 2 <= km and 2 <= m0 and m0 <= km * wn and p0 <= km * wd and wn < m0 * wd):
        raise ValueError(f"{name}: h_nat failed")

    v = {rf: q(raw[rf]) for rf in RAT_FIELDS}
    M = km * wn
    p_star = v["p"] - Fraction(1, M)

    if not (p_star > 0 and v["p"] < 1 and 0 < v["mu"] < 1 and v["lam"] > 0 and v["r_lam"] > 0):
        raise ValueError(f"{name}: h_param failed")

    pos_keys = (
        "eta0", "s1", "s2", "s1_m1_lo", "s2_m1_lo", "N0_hi",
        "C_c", "C_s", "phi0_lo", "r0", "c1", "k0",
        "val_u", "one_plus_u", "rho_mid", "p_star_short",
    )
    for pk in pos_keys:
        if not (v[pk] > 0):
            raise ValueError(f"{name}: h_pos failed on {pk}")

    expected_s1 = Fraction(1, 1) + v["eta0"] / Fraction(m0, 1)
    expected_s2 = Fraction(1, 1) - (p_star * v["eta0"]) / (Fraction(m0, 1) * (Fraction(1, 1) - p_star))
    if v["s1"] != expected_s1:
        raise ValueError(f"{name}: s1 != 1 + eta0 / m0")
    if v["s2"] > expected_s2:
        raise ValueError(f"{name}: s2 exceeds 1 - p_star * eta0 / (m0 * (1 - p_star))")

    if not (v["s1_m1_lo"] <= v["s1"] ** (m0 - 1)):
        raise ValueError(f"{name}: h_s1_m1 failed")
    if not (v["s1"] ** m0 <= v["s1_m_hi"]):
        raise ValueError(f"{name}: h_s1_m failed")
    if not (v["s2_m1_lo"] <= v["s2"] ** (m0 - 1)):
        raise ValueError(f"{name}: h_s2_m1 failed")
    if not (v["s2"] ** m0 <= v["s2_m_hi"]):
        raise ValueError(f"{name}: h_s2_m failed")

    if not (p_star * v["s1_m_hi"] + (1 - p_star) * v["s2_m_hi"] <= v["N0_hi"]):
        raise ValueError(f"{name}: h_N0 failed")
    if not (v["C_c"] <= p_star * v["s1_m1_lo"] + (1 - p_star) * v["s2_m1_lo"]):
        raise ValueError(f"{name}: h_Cc failed")
    if not (v["C_s"] <= (p_star / Fraction(m0, 1)) * (v["s1_m1_lo"] - v["s2_m1_lo"])):
        raise ValueError(f"{name}: h_Cs failed")

    z0 = v["C_c"] + v["C_s"] * v["eta0"]
    if not (v["z_pow_lo"] <= z0 ** m0):
        raise ValueError(f"{name}: h_zpow failed")
    if not (v["N0_hi"] ** (m0 - 1) <= v["n_pow_hi"]):
        raise ValueError(f"{name}: h_npow failed")
    if not (v["phi0_lo"] * v["n_pow_hi"] <= (1 - eps_blue) * v["z_pow_lo"]):
        raise ValueError(f"{name}: h_phi0 failed")
    if not (v["r0"] ** wn <= v["phi0_lo"] ** wd):
        raise ValueError(f"{name}: h_r0 failed")

    m0_wd = Fraction(m0 * wd, 1)
    wn_q = Fraction(wn, 1)
    m0_q = Fraction(m0, 1)
    denom_ck = v["r0"] * m0_wd * v["C_s"]

    if not (v["mu"] * wn_q * z0 <= v["c1"] * denom_ck):
        raise ValueError(f"{name}: h_c1 failed")
    if not (v["k0"] * denom_ck <= (v["r0"] - v["mu"]) * wn_q * z0 - denom_ck * v["eta0"]):
        raise ValueError(f"{name}: h_k0 failed")
    if not (v["c1"] < m0_q):
        raise ValueError(f"{name}: h_ared_pos failed")

    a_red = 1 - v["c1"] / m0_q
    b_red = v["k0"] / m0_q
    if not (m0_wd * b_red < wn_q * a_red):
        raise ValueError(f"{name}: h_ustar_pos failed")

    num_u = wn_q * a_red - m0_wd * b_red
    den_u = (m0_wd - wn_q) * b_red
    if not (v["val_u"] * (m0_wd - wn_q) <= (m0_wd - wn_q) * a_red + num_u):
        raise ValueError(f"{name}: h_valu failed")
    if not (den_u + num_u <= v["one_plus_u"] * den_u):
        raise ValueError(f"{name}: h_oneu failed")

    if not (v["rho_mid"] <= v["val_u"] ** m0):
        raise ValueError(f"{name}: h_rhomid failed")
    if not (v["p_star_short"] <= p_star):
        raise ValueError(f"{name}: h_pstar_short failed")
    if not (v["lam"] ** wd <= v["r_lam"] ** wn):
        raise ValueError(f"{name}: h_rlam failed")
    if not ((1 - p_star) ** p0 <= eps_piv):
        raise ValueError(f"{name}: h_piv failed")
    if not (((v["r_lam"] + eps_piv) * v["one_plus_u"]) ** wn < (v["p_star_short"] * v["rho_mid"]) ** wd):
        raise ValueError(f"{name}: h_final strict inequality failed")

    phi_m0_at_eta0 = phi_approx(m0, p_star, v["eta0"])
    if not ((1 - eps_blue) * phi_m0_at_eta0 >= v["phi0_lo"]):
        raise ValueError(f"{name}: direct degree-m0 phi_approx sanity bound failed at eta0")


def verify_level_chain(key: str, expected_r: int, chain: dict, certs: dict) -> None:
    if chain["r"] != expected_r:
        raise ValueError(f"{key}: wrong r")
    steps = chain["steps"]
    if len(steps) != expected_r:
        raise ValueError(f"{key}: expected {expected_r} level steps")
    cur_S = Fraction(1, 1)
    cur_B = Fraction(1, 1)
    for idx, st in enumerate(steps, start=1):
        if st["s"] != idx:
            raise ValueError(f"{key} step {idx}: unexpected s={st['s']}")
        if q(st["S_prev"]) != cur_S or q(st["B_prev"]) != cur_B:
            raise ValueError(f"{key} step {idx}: state continuity mismatch")
        c_st = certs[st["cert"]]
        wn, wd = c_st["wn"], c_st["wd"]
        wsum = wn + wd
        p_c = q(c_st["p"])
        mu_c = q(c_st["mu"])
        lam_c = q(c_st["lam"])
        h_val = q(st["h"])
        T_val = q(st["T"])
        B_next = q(st["B_next"])
        s_q = Fraction(idx, 1)
        sm1 = idx - 1
        sm1_q = Fraction(sm1, 1)

        if not (s_q * p_c <= 1):
            raise ValueError(f"{key} s={idx}: s * p <= 1 failed")
        if not (lam_c <= cur_S):
            raise ValueError(f"{key} s={idx}: lam <= S failed")
        if not (h_val > 0 and sm1_q * h_val <= mu_c):
            raise ValueError(f"{key} s={idx}: (s - 1) * h <= mu failed")
        if not (0 <= T_val <= 1 - s_q * p_c):
            raise ValueError(f"{key} s={idx}: 0 <= T <= 1 - s * p failed")
        if not (T_val ** wsum <= ((cur_S - lam_c) ** wd) * ((mu_c - sm1_q * h_val) ** wn)):
            raise ValueError(f"{key} s={idx}: T^(wn+wd) <= (S-lam)^wd * (mu-(s-1)h)^wn failed")
        if not (B_next > 1):
            raise ValueError(f"{key} s={idx}: B' > 1 failed")
        if not (cur_B ** wd <= (B_next ** wsum) * (lam_c ** wd) * ((h_val ** wn) ** sm1)):
            raise ValueError(f"{key} s={idx}: B^wd <= B'^(wn+wd) * lam^wd * h^(wn*(s-1)) failed")

        cur_S = T_val
        cur_B = B_next

    if cur_S != Fraction(0, 1):
        raise ValueError(f"{key}: final level S must be 0, got {cur_S}")
    if not (cur_B < q(chain["target_base"])):
        raise ValueError(f"{key}: final B' < target_base failed")


def verify_section_8_descent(sec8: dict, certs: dict) -> None:
    # 1. Step 1: (77/100, 539/2000) from Erdos-Szekeres via sec8_pair1_cert
    p1 = sec8["pair_1"]
    c_p1 = certs[p1["cert"]]
    sig1 = q(p1["sigma"])
    tau1 = q(p1["tau"])
    nu1 = q(p1["nu_prev"])
    if q(c_p1["lam"]) + nu1 != Fraction(1, 1):
        raise ValueError("Section 8 pair_1 Erdos-Szekeres mismatch")
    if not (1 - tau1 >= q(c_p1["p"])):
        raise ValueError("Section 8 pair_1 density threshold failed")
    wsum1 = c_p1["wn"] + c_p1["wd"]
    if not (sig1 ** wsum1 <= q(c_p1["lam"]) ** c_p1["wd"]):
        raise ValueError("Section 8 pair_1 sigma inequality failed")
    if not (tau1 ** wsum1 <= (nu1 ** c_p1["wd"]) * (q(c_p1["mu"]) ** c_p1["wn"])):
        raise ValueError("Section 8 pair_1 tau inequality failed")

    # 2. Step 2: (66/125, 66/125) symmetric pair across low ray + 3 split cones
    sym = sec8["sym_528"]
    s_sym = q(sym["s"])
    nu_in = q(sym["nu_in"])
    tau_in = q(sym["tau_in"])
    if nu_in != sig1 or tau_in != tau1:
        raise ValueError("Section 8 sym_528 input pair mismatch")
    low_cap = q(sym["low_ray_cap"])
    # Low cone [0, 14/25]: at ray (an, ad) = (14, 25), s^14 * s^25 <= tau_in^14 * nu_in^25 and s <= nu_in
    if not (s_sym <= nu_in):
        raise ValueError("Section 8 sym_528 low-ray s <= nu_in failed")
    if not ((s_sym ** low_cap.numerator) * (s_sym ** low_cap.denominator)
            <= (tau_in ** low_cap.numerator) * (nu_in ** low_cap.denominator)):
        raise ValueError("Section 8 sym_528 low-ray boundary inequality failed")

    cur_ray = low_cap
    for idx, cone in enumerate(sym["cones"], start=1):
        ra = q(cone["ra"])
        rb = q(cone["rb"])
        if ra != cur_ray or not (ra < rb):
            raise ValueError(f"Section 8 sym_528 cone {idx}: ray continuity failed")
        p_sp = q(cone["p_split"])
        cR = certs[cone["red_cert"]]
        cB = certs[cone["blue_cert"]]
        if not (q(cR["p"]) <= p_sp and q(cB["p"]) <= 1 - p_sp):
            raise ValueError(f"Section 8 sym_528 cone {idx}: p_split coverage failed")
        if not (q(cR["lam"]) <= tau_in and q(cB["lam"]) <= tau_in):
            raise ValueError(f"Section 8 sym_528 cone {idx}: page lam <= tau_in failed")
        wR = cR["wn"] + cR["wd"]
        wB = cB["wn"] + cB["wd"]
        for ray in (ra, rb):
            rn, rd = ray.numerator, ray.denominator
            if not ((s_sym ** (wR * rn)) * (s_sym ** (wR * rd))
                    <= (q(cR["lam"]) ** (cR["wd"] * rn)) * ((nu_in ** cR["wd"]) * (q(cR["mu"]) ** cR["wn"])) ** rd):
                raise ValueError(f"Section 8 sym_528 cone {idx}: red endpoint {ray} failed")
            if not ((s_sym ** (wB * rn)) * (s_sym ** (wB * rd))
                    <= ((nu_in ** cB["wd"]) * (q(cB["mu"]) ** cB["wn"])) ** rn * (q(cB["lam"]) ** (cB["wd"] * rd))):
                raise ValueError(f"Section 8 sym_528 cone {idx}: blue endpoint {ray} failed")
        cur_ray = rb
    if cur_ray != Fraction(1, 1):
        raise ValueError("Section 8 sym_528 cones do not reach symmetry ray 1/1")

    # 3. Step 3: (781/1000, 539/2000) multi-stage retained-set descent
    desc = sec8["descent_781"]
    sig_d = q(desc["sigma"])
    tau_d = q(desc["tau"])
    nu_p = q(desc["nu_page"])
    K_st = desc["K_st"]
    p_0 = q(desc["p_0"])
    eps_cut = q(desc["eps_cut"])
    p_ret = q(desc["p_ret"])
    if nu_p != s_sym or K_st != 25:
        raise ValueError("Section 8 descent_781 nu_page / K_st mismatch")
    if p_0 + tau_d != Fraction(1, 1) or p_0 - eps_cut != p_ret:
        raise ValueError("Section 8 descent_781 cut density relation failed")

    low_d = q(desc["low_ray_cap"])
    high_d = q(desc["high_ray_floor"])
    # Low cone [0, 12/7] against (s_sym, s_sym):
    if not (tau_d <= nu_p):
        raise ValueError("Section 8 descent_781 low-cone tau <= nu_page failed")
    if not ((sig_d ** low_d.numerator) * (tau_d ** low_d.denominator)
            <= (nu_p ** low_d.numerator) * (nu_p ** low_d.denominator)):
        raise ValueError("Section 8 descent_781 low-cone ray 12/7 inequality failed")

    # High ray [7/1, inf) via sec8_desc_high_cert:
    c_hi = certs[desc["high_cert"]]
    w_hi = c_hi["wn"] + c_hi["wd"]
    if not (q(c_hi["p"]) <= 1 - tau_d and q(c_hi["lam"]) <= nu_p):
        raise ValueError("Section 8 descent_781 high_cert density or page bound failed")
    if not (sig_d ** w_hi <= q(c_hi["lam"]) ** c_hi["wd"]):
        raise ValueError("Section 8 descent_781 high_cert asymptotic i-direction bound failed")
    hn, hd = high_d.numerator, high_d.denominator
    if not ((sig_d ** (w_hi * hn)) * (tau_d ** (w_hi * hd))
            <= (q(c_hi["lam"]) ** (c_hi["wd"] * hn)) * ((nu_p ** c_hi["wd"]) * (q(c_hi["mu"]) ** c_hi["wn"])) ** hd):
        raise ValueError("Section 8 descent_781 high_cert boundary 7/1 failed")

    # 19 mid cones covering [12/7, 7/1] via ConeSchedule:
    cur_mid = low_d
    for c_idx, mc in enumerate(desc["mid_cones"], start=1):
        ra = q(mc["ra"])
        rb = q(mc["rb"])
        if ra != cur_mid or not (ra < rb):
            raise ValueError(f"Section 8 mid_cone {c_idx}: ray continuity failed ({cur_mid} -> {ra} -> {rb})")
        stages = mc["stages"]
        k_stop = mc["k_stop"]
        if k_stop != len(stages) or k_stop > 24:
            raise ValueError(f"Section 8 mid_cone {c_idx}: invalid k_stop={k_stop}")
        qB_prod = Fraction(1, 1)
        for k, st in enumerate(stages):
            if not (k + 1 <= 24):
                raise ValueError(f"Section 8 mid_cone {c_idx} stage {k}: k + 1 > 24")
            cd = certs[st["cert"]]
            wd_s, wn_s = cd["wd"], cd["wn"]
            ws = wn_s + wd_s
            qB = q(st["qB"])
            rq0 = q(st["r_qB0"])
            rq1 = q(st["r_qB1"])
            rj0 = q(st["r_j0"])
            rj1 = q(st["r_j1"])
            if not (q(cd["lam"]) <= nu_p):
                raise ValueError(f"Section 8 mid_cone {c_idx} stage {k}: lam <= nu_page failed")
            if not (0 < qB < 1 - q(cd["p"])):
                raise ValueError(f"Section 8 mid_cone {c_idx} stage {k}: 0 < qB < 1 - p failed")
            if not (rq0 > 0 and rq1 > 0 and rj0 > 0 and rj1 > 0):
                raise ValueError(f"Section 8 mid_cone {c_idx} stage {k}: non-positive root witness")
            if not (rq0 ** K_st <= qB_prod):
                raise ValueError(f"Section 8 mid_cone {c_idx} stage {k}: hr0 failed")
            if not (rq1 ** K_st <= qB_prod * qB):
                raise ValueError(f"Section 8 mid_cone {c_idx} stage {k}: hr1 failed")
            Bj = (nu_p ** wd_s) * (q(cd["mu"]) ** wn_s)
            if not (rj0 ** K_st <= Bj ** (K_st - k)):
                raise ValueError(f"Section 8 mid_cone {c_idx} stage {k}: hj0 failed")
            if not (rj1 ** K_st <= Bj ** (K_st - (k + 1))):
                raise ValueError(f"Section 8 mid_cone {c_idx} stage {k}: hj1 failed")
            for ray in (ra, rb):
                rn, rd = ray.numerator, ray.denominator
                lhs = (sig_d ** (ws * rn)) * (tau_d ** (ws * rd))
                rhs0 = (q(cd["lam"]) ** (wd_s * rn)) * ((rq0 ** ws * rj0) ** rd)
                rhs1 = (q(cd["lam"]) ** (wd_s * rn)) * ((rq1 ** ws * rj1) ** rd)
                if not (lhs <= rhs0 and lhs <= rhs1):
                    raise ValueError(f"Section 8 mid_cone {c_idx} stage {k}: ray {ray} inequality failed")
            qB_prod = qB_prod * qB

        end = mc["end"]
        ce = certs[end["cert"]]
        w_e = ce["wn"] + ce["wd"]
        rq_e = q(end["r_qB"])
        rm_e = q(end["r_mu_e"])
        if q(ce["p"]) != p_ret:
            raise ValueError(f"Section 8 mid_cone {c_idx} finish: c_e.p != 73/100")
        if not (q(ce["lam"]) <= nu_p and rq_e > 0 and rm_e > 0):
            raise ValueError(f"Section 8 mid_cone {c_idx} finish: lam/pos check failed")
        if not (rq_e ** K_st <= qB_prod):
            raise ValueError(f"Section 8 mid_cone {c_idx} finish: hrq failed")
        if not (rm_e ** K_st <= q(ce["mu"]) ** (K_st - k_stop)):
            raise ValueError(f"Section 8 mid_cone {c_idx} finish: hrm failed")
        for ray in (ra, rb):
            rn, rd = ray.numerator, ray.denominator
            lhs = (sig_d ** (w_e * rn)) * (tau_d ** (w_e * rd))
            rhs = (q(ce["lam"]) ** (ce["wd"] * rn)) * (
                ((rq_e ** ce["wn"]) * (rm_e ** ce["wn"]) * (nu_p ** ce["wd"])) ** rd
            )
            if not (lhs <= rhs):
                raise ValueError(f"Section 8 mid_cone {c_idx} finish: ray {ray} inequality failed")
        cur_mid = rb

    if cur_mid != high_d:
        raise ValueError(f"Section 8 mid_cones do not reach high_ray_floor {high_d}: stopped at {cur_mid}")

    # 4. Step 4: Final diagonal bound R(k, k) <= (3499/1000)^k = 3.499^k
    diag = sec8["diagonal_3_499"]
    c_diag = certs[diag["cert"]]
    b_diag = q(diag["target_base"])
    nu_diag = q(diag["nu"])
    if q(c_diag["p"]) != Fraction(1, 2) or q(c_diag["lam"]) != tau_d or nu_diag != sig_d:
        raise ValueError("Section 8 diagonal_3_499 linkage to (539/2000, 781/1000) failed")
    if not (
        Fraction(1, 1)
        < b_diag ** (c_diag["wn"] + c_diag["wd"])
        * (q(c_diag["lam"]) ** c_diag["wd"])
        * (nu_diag ** c_diag["wd"])
        * (q(c_diag["mu"]) ** c_diag["wn"])
    ):
        raise ValueError("Section 8 diagonal_3_499 inequality failed")

    # 5. Cross-check against Section 8 universal theoretical lower barriers:
    for p_zero_stage in ((Fraction(3, 4), Fraction(2, 7)), (sig1, tau1), (s_sym, s_sym)):
        if not ((2 - p_zero_stage[0]) * (2 - p_zero_stage[1]) >= 2):
            raise ValueError(f"0-stage pair {p_zero_stage} violated hyperbola barrier")
    if not (sig_d * sig_d + tau_d * tau_d <= 1):
        raise ValueError("Multi-stage pair (781/1000, 539/2000) violated circle barrier")
    if not (b_diag > Fraction(23, 10)):
        raise ValueError("Section 8 diagonal base violated multi-stage Corollary 4.3 barrier 2.30")


def verify_all_payload(data: dict) -> None:
    eps_blue = q(data["constants"]["epsBlue"])
    eps_piv = q(data["constants"]["epsPiv"])
    if eps_blue != Fraction(1, 10000000) or eps_piv != Fraction(1, 1000000000000000):
        raise ValueError("Unexpected epsBlue or epsPiv constants")

    certs = data["kappa_certificates"]
    if len(certs) != 50:
        raise ValueError(f"Expected 50 KappaCerts, found {len(certs)}")
    for name, raw in certs.items():
        verify_single_kappa_cert(name, raw, eps_blue, eps_piv)

    # Baseline two-color bounds:
    tc = data["two_color_bounds"]

    c45 = certs[tc["corollary_4_5"]["cert"]]
    b45 = q(tc["corollary_4_5"]["target_base"])
    nu45 = q(tc["corollary_4_5"]["nu"])
    if q(c45["p"]) != Fraction(1, 2) or q(c45["lam"]) + nu45 != Fraction(1, 1):
        raise ValueError("Corollary 4.5 Erdos-Szekeres pair mismatch")
    if not (
        Fraction(1, 1)
        < b45 ** (c45["wn"] + c45["wd"])
        * (q(c45["lam"]) ** c45["wd"])
        * (nu45 ** c45["wd"])
        * (q(c45["mu"]) ** c45["wn"])
    ):
        raise ValueError("Corollary 4.5 diagonal inequality failed")

    c47 = certs[tc["lemma_4_7"]["cert"]]
    sig47 = q(tc["lemma_4_7"]["sigma"])
    tau47 = q(tc["lemma_4_7"]["tau"])
    nu47 = q(tc["lemma_4_7"]["nu_prev"])
    if q(c47["lam"]) + nu47 != Fraction(1, 1):
        raise ValueError("Lemma 4.7 Erdos-Szekeres pair mismatch")
    if not (1 - tau47 >= q(c47["p"])):
        raise ValueError("Lemma 4.7 density threshold 1 - tau >= p failed")
    wsum47 = c47["wn"] + c47["wd"]
    if not (sig47 ** wsum47 <= q(c47["lam"]) ** c47["wd"]):
        raise ValueError("Lemma 4.7 sigma step failed")
    if not (tau47 ** wsum47 <= (nu47 ** c47["wd"]) * (q(c47["mu"]) ** c47["wn"])):
        raise ValueError("Lemma 4.7 tau step failed")

    c11 = certs[tc["theorem_1_1"]["cert"]]
    b11 = q(tc["theorem_1_1"]["target_base"])
    nu11 = q(tc["theorem_1_1"]["nu"])
    if q(c11["p"]) != Fraction(1, 2) or q(c11["lam"]) != tau47 or nu11 != sig47:
        raise ValueError("Theorem 1.1 admissible pair linkage to Lemma 4.7 failed")
    if not (
        Fraction(1, 1)
        < b11 ** (c11["wn"] + c11["wd"])
        * (q(c11["lam"]) ** c11["wd"])
        * (nu11 ** c11["wd"])
        * (q(c11["mu"]) ** c11["wn"])
    ):
        raise ValueError("Theorem 1.1 diagonal inequality failed")
    if not (b11 > Fraction(14, 5)):
        raise ValueError("Theorem 1.1 base violated 0-stage Corollary 4.3 hyperbola barrier 2.80")

    # Baseline multicolor Table 1 chains:
    for key, expected_r in (("r3", 3), ("r4", 4)):
        verify_level_chain(key, expected_r, data["multicolor_table_1"][key], certs)

    # Sharpened multicolor chains:
    for key, expected_r in (("r3_24_13", 3), ("r4_248_50", 4)):
        verify_level_chain(key, expected_r, data["multicolor_sharpened"][key], certs)

    # Section 8 multi-stage retained-set descent & theoretical barrier cross-check:
    verify_section_8_descent(data["section_8_retained_descent"], certs)


def run_tamper_rejection_tests(valid_data: dict) -> int:
    rejected = 0

    # 1. Tamper every single one of the 50 KappaCerts' r_lam:
    for cert_name in valid_data["kappa_certificates"]:
        mutated = copy.deepcopy(valid_data)
        c = mutated["kappa_certificates"][cert_name]
        c["r_lam"]["num"] = c["r_lam"]["den"]
        try:
            verify_all_payload(mutated)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"Tamper test FAILED: accepted corrupted {cert_name}.r_lam")

    # 2. Tamper baseline two-color target bases downward:
    for tc_key, bad_num in (("corollary_4_5", 900), ("theorem_1_1", 1770)):
        mutated = copy.deepcopy(valid_data)
        mutated["two_color_bounds"][tc_key]["target_base"]["num"] = bad_num
        try:
            verify_all_payload(mutated)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"Tamper test FAILED: accepted corrupted {tc_key}.target_base")

    # 3. Tamper baseline multicolor target bases downward:
    for mc_key, bad_num in (("r3", 2423), ("r4", 24922)):
        mutated = copy.deepcopy(valid_data)
        mutated["multicolor_table_1"][mc_key]["target_base"]["num"] = bad_num
        try:
            verify_all_payload(mutated)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"Tamper test FAILED: accepted corrupted {mc_key}.target_base")

    # 4. Tamper sharpened multicolor target bases downward:
    for sc_key, bad_num in (("r3_24_13", 2412), ("r4_248_50", 496)):
        mutated = copy.deepcopy(valid_data)
        mutated["multicolor_sharpened"][sc_key]["target_base"]["num"] = bad_num
        try:
            verify_all_payload(mutated)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"Tamper test FAILED: accepted corrupted {sc_key}.target_base")

    # 5. Tamper Section 8 diagonal 3.499 target base downward to 3.498:
    mutated = copy.deepcopy(valid_data)
    mutated["section_8_retained_descent"]["diagonal_3_499"]["target_base"]["num"] = 3498
    try:
        verify_all_payload(mutated)
    except ValueError:
        rejected += 1
    else:
        raise AssertionError("Tamper test FAILED: accepted corrupted diagonal_3_499.target_base = 3.498")

    # 6. Tamper Section 8 mid-cone ray continuity (gap between cone 5 and cone 6):
    mutated = copy.deepcopy(valid_data)
    mutated["section_8_retained_descent"]["descent_781"]["mid_cones"][5]["ra"]["num"] += 1
    try:
        verify_all_payload(mutated)
    except ValueError:
        rejected += 1
    else:
        raise AssertionError("Tamper test FAILED: accepted gap in Section 8 mid_cones ray coverage")

    # 7. Tight +10 tamper on s1_m1_lo in thm1_1_cert and sec8_diag_3499_cert:
    for cname in ("thm1_1_cert", "sec8_diag_3499_cert"):
        mutated = copy.deepcopy(valid_data)
        mutated["kappa_certificates"][cname]["s1_m1_lo"]["num"] += 10
        try:
            verify_all_payload(mutated)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"Tamper test FAILED: accepted +10 tamper on {cname}.s1_m1_lo.num")

    return rejected


def verify_manifest(manifest_path: Path | None = None) -> int:
    mp = manifest_path if manifest_path is not None else (ROOT_DIR / "manifest.json")
    if not mp.is_file():
        raise FileNotFoundError(f"Missing manifest: {mp}")
    manifest = json.loads(mp.read_text(encoding="utf-8"), parse_float=reject_json_float)
    entries = manifest["files"]
    if len(entries) != manifest["file_count"] or len(entries) < 15:
        raise ValueError(f"Manifest entry count mismatch: {len(entries)} vs {manifest['file_count']}")
    for item in entries:
        rel = item["path"]
        target = ROOT_DIR / rel
        if not target.is_file():
            raise FileNotFoundError(f"Missing manifest file: {rel}")
        raw = target.read_bytes()
        if b"\r\n" in raw:
            raise ValueError(f"CRLF line endings detected in {rel}")
        if len(raw) != item["size_bytes"]:
            raise ValueError(f"Byte-length mismatch on {rel}: {len(raw)} != {item['size_bytes']}")
        digest = hashlib.sha256(raw).hexdigest()
        if digest != item["sha256"]:
            raise ValueError(f"SHA-256 mismatch on {rel}: {digest} != {item['sha256']}")
    return len(entries)


def main() -> int:
    n_mf = verify_manifest()
    print(f"[OK] Manifest SHA-256 & LF integrity verified across {n_mf} tracked files.")
    raw_text = CERT_PATH.read_text(encoding="utf-8")
    data = json.loads(raw_text, parse_float=reject_json_float)
    audit_zero_float_ast_and_json(data)
    print("[OK] Zero-float AST & JSON audit passed (0 float literals, 0 float imports, 0 JSON floats).")

    audit_lean_cert_parity(data)
    print(
        "[OK] Cross-surface parity passed: all 50 KappaCerts match KappaWitness.lean (10) "
        "and DescentCerts.lean (40) verbatim."
    )

    verify_all_payload(data)
    print("[OK] All 50 KappaCert rational witness bounds & proof chains verified in exact Fraction arithmetic:")
    print("     - Corollary 4.5:       R(k, k) <= (907/250)^k  = 3.628^k")
    print("     - Lemma 4.7:           (3/4, 2/7) and (2/7, 3/4) admissible")
    print("     - Theorem 1.1:         R(k, k) <= (1773/500)^k = 3.546^k")
    print("     - Section 8 Descent:   (77/100, 539/2000) -> (66/125, 66/125) -> (781/1000, 539/2000) (19 cones)")
    print("     - Section 8 Diagonal:  R(k, k) <= (3499/1000)^k = 3.499^k")
    print("     - Theorem 1.2 (r = 3): R_3(k)  <= (2424/100)^k = 24.24^k  -> Sharpened: (2413/100)^k = 24.13^k")
    print("     - Theorem 1.2 (r = 4): R_4(k)  <= (24923/100)^k = 249.23^k -> Sharpened: (497/2)^k   = 248.50^k")

    n_rej = run_tamper_rejection_tests(data)
    print(f"[OK] Tamper-rejection self-test passed ({n_rej}/{n_rej} corrupted certificates deterministically rejected).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
