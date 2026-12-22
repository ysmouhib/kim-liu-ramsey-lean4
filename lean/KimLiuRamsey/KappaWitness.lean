import KimLiuRamsey.ConvexRat

/-!
# KimLiuRamsey.KappaWitness

Finitary, root-free, calculus-free rational witness theory (`KappaCert`) and general
soundness theorem (`kappaCert_refutes_both_fail`) corresponding to Lemma 4.4 and the
analytic contradiction of Claim 5.1 in Kim & Liu (`arXiv:2612.22375`, Dec 14, 2026),
together with kernel-verified (`by decide`, zero `native_decide`, zero axioms) certificates
for all 10 applications in the paper.
-/

namespace KimLiuRamsey

def epsBlue : Rat := (1 : Rat) / 10000000
def epsPiv  : Rat := (1 : Rat) / 1000000000000000

def phiApprox (M : Nat) (p_star η : Rat) : Rat :=
  p_star * fApprox M η + (1 - p_star) * fApprox M (-(p_star * η) / (1 - p_star))

structure KappaCert where
  p : Rat
  mu : Rat
  lam : Rat
  wn : Nat
  wd : Nat
  km : Nat
  m0 : Nat
  p0 : Nat
  eta0 : Rat
  s1 : Rat
  s2 : Rat
  s1_m1_lo : Rat
  s1_m_hi : Rat
  s2_m1_lo : Rat
  s2_m_hi : Rat
  N0_hi : Rat
  C_c : Rat
  C_s : Rat
  z_pow_lo : Rat
  n_pow_hi : Rat
  phi0_lo : Rat
  r0 : Rat
  c1 : Rat
  k0 : Rat
  val_u : Rat
  one_plus_u : Rat
  rho_mid : Rat
  r_lam : Rat
  p_star_short : Rat
  h_nat : 1 ≤ wn ∧ 1 ≤ wd ∧ 2 ≤ km ∧ 2 ≤ m0 ∧ m0 ≤ km * wn ∧ p0 ≤ km * wd ∧ wn < m0 * wd
  h_param : 0 < p - 1 / ((km * wn : Nat) : Rat) ∧ p < 1 ∧ 0 < mu ∧ mu < 1 ∧ 0 < lam ∧ 0 < r_lam
  h_pos : 0 < eta0 ∧ 0 < s1 ∧ 0 < s2 ∧ 0 < s1_m1_lo ∧ 0 < s2_m1_lo ∧ 0 < N0_hi ∧
          0 < C_c ∧ 0 < C_s ∧ 0 < phi0_lo ∧ 0 < r0 ∧ 0 < c1 ∧ 0 < k0 ∧
          0 < val_u ∧ 0 < one_plus_u ∧ 0 < rho_mid ∧ 0 < p_star_short
  h_s1_m1 : s1_m1_lo ≤ s1 ^ (m0 - 1)
  h_s1_m  : s1 ^ m0 ≤ s1_m_hi
  h_s2_m1 : s2_m1_lo ≤ s2 ^ (m0 - 1)
  h_s2_m  : s2 ^ m0 ≤ s2_m_hi
  h_N0 : (p - 1 / ((km * wn : Nat) : Rat)) * s1_m_hi +
         (1 - (p - 1 / ((km * wn : Nat) : Rat))) * s2_m_hi ≤ N0_hi
  h_Cc : C_c ≤ (p - 1 / ((km * wn : Nat) : Rat)) * s1_m1_lo +
         (1 - (p - 1 / ((km * wn : Nat) : Rat))) * s2_m1_lo
  h_Cs : C_s ≤ ((p - 1 / ((km * wn : Nat) : Rat)) / (m0 : Rat)) * (s1_m1_lo - s2_m1_lo)
  h_zpow : z_pow_lo ≤ (C_c + C_s * eta0) ^ m0
  h_npow : N0_hi ^ (m0 - 1) ≤ n_pow_hi
  h_phi0 : phi0_lo * n_pow_hi ≤ (1 - epsBlue) * z_pow_lo
  h_r0   : r0 ^ wn ≤ phi0_lo ^ wd
  h_c1 : mu * (wn : Rat) * (C_c + C_s * eta0) ≤ c1 * (r0 * ((m0 * wd : Nat) : Rat) * C_s)
  h_k0 : k0 * (r0 * ((m0 * wd : Nat) : Rat) * C_s) ≤
         (r0 - mu) * (wn : Rat) * (C_c + C_s * eta0) - r0 * ((m0 * wd : Nat) : Rat) * C_s * eta0
  h_ared_pos : c1 < (m0 : Rat)
  h_ustar_pos : ((m0 * wd : Nat) : Rat) * (k0 / (m0 : Rat)) < (wn : Rat) * (1 - c1 / (m0 : Rat))
  h_valu : val_u * (((m0 * wd : Nat) : Rat) - (wn : Rat)) ≤
           (((m0 * wd : Nat) : Rat) - (wn : Rat)) * (1 - c1 / (m0 : Rat)) +
           ((wn : Rat) * (1 - c1 / (m0 : Rat)) - ((m0 * wd : Nat) : Rat) * (k0 / (m0 : Rat)))
  h_oneu : (((m0 * wd : Nat) : Rat) - (wn : Rat)) * (k0 / (m0 : Rat)) +
           ((wn : Rat) * (1 - c1 / (m0 : Rat)) - ((m0 * wd : Nat) : Rat) * (k0 / (m0 : Rat))) ≤
           one_plus_u * ((((m0 * wd : Nat) : Rat) - (wn : Rat)) * (k0 / (m0 : Rat)))
  h_rhomid : rho_mid ≤ val_u ^ m0
  h_pstar_short : p_star_short ≤ p - 1 / ((km * wn : Nat) : Rat)
  h_rlam : lam ^ wd ≤ r_lam ^ wn
  h_piv  : (1 - (p - 1 / ((km * wn : Nat) : Rat))) ^ p0 ≤ epsPiv
  h_final : ((r_lam + epsPiv) * one_plus_u) ^ wn < (p_star_short * rho_mid) ^ wd

namespace KappaCert

def M (c : KappaCert) : Nat := c.km * c.wn
def d1 (c : KappaCert) : Nat := c.km * c.wd
def d2 (c : KappaCert) : Nat := c.km * c.wn
def p_star (c : KappaCert) : Rat := c.p - 1 / ((c.km * c.wn : Nat) : Rat)

theorem p_star_pos (c : KappaCert) : 0 < c.p_star := c.h_param.1

theorem p_star_lt_one (c : KappaCert) : c.p_star < 1 := by
  unfold p_star
  have hp1 : c.p < 1 := c.h_param.2.1
  have hM_pos : (0 : Rat) < ((c.km * c.wn : Nat) : Rat) := by
    have h1 := c.h_nat.2.2.2.1
    have h2 := c.h_nat.2.2.2.2.1
    exact_mod_cast (by omega : 0 < c.km * c.wn)
  have hinv_pos : (0 : Rat) < 1 / ((c.km * c.wn : Nat) : Rat) :=
    rat_div_pos (by grind only : (0 : Rat) < 1) hM_pos
  grind only

theorem lam_d1_le_rlam_d2 (c : KappaCert) : c.lam ^ c.d1 ≤ c.r_lam ^ c.d2 := by
  unfold d1 d2
  rw [Nat.mul_comm c.km c.wd, Nat.mul_comm c.km c.wn, rat_pow_mul, rat_pow_mul]
  have hlam0 : 0 < c.lam := c.h_param.2.2.2.2.1
  exact rat_pow_le_pow (rat_pow_nonneg (by grind only : 0 ≤ c.lam) c.wd) c.h_rlam c.km

theorem one_sub_pstar_d1_le_epsPiv (c : KappaCert) : (1 - c.p_star) ^ c.d1 ≤ epsPiv := by
  unfold d1
  have hp0 := c.p_star_pos
  have hp1 := c.p_star_lt_one
  have h0 : 0 ≤ 1 - c.p_star := by grind only
  have h1 : 1 - c.p_star ≤ 1 := by grind only
  have hanti := rat_pow_anti_exp h0 h1 c.h_nat.2.2.2.2.2.1
  exact Rat.le_trans hanti c.h_piv

end KappaCert

theorem phiApprox_nonneg (M : Nat) {p_star : Rat} (hp0 : 0 ≤ p_star) (hp1 : p_star ≤ 1) (η : Rat) :
    0 ≤ phiApprox M p_star η := by
  unfold phiApprox
  have h1mp : 0 ≤ 1 - p_star := by grind only
  have h1 := Rat.mul_nonneg hp0 (fApprox_nonneg M η)
  have h2 := Rat.mul_nonneg h1mp (fApprox_nonneg M (-(p_star * η) / (1 - p_star)))
  grind only

/-- Step 1 of `KappaCert` soundness: degree-`c.m0` Hölder linear lower bound on `phiApprox`. -/
theorem kappaCert_step1_phi (c : KappaCert) {η : Rat} (hη : 0 ≤ η) :
    c.phi0_lo * ((c.C_c + c.C_s * η) / (c.C_c + c.C_s * c.eta0)) ^ c.m0 ≤
      (1 - epsBlue) * phiApprox c.M c.p_star η := by
  have hm0_ge2 : 2 ≤ c.m0 := c.h_nat.2.2.2.1
  have hMm0 : c.m0 ≤ c.M := c.h_nat.2.2.2.2.1
  have hm0_pos : (0 : Rat) < (c.m0 : Rat) := by exact_mod_cast (by omega : 0 < c.m0)
  have hm0_ne : (c.m0 : Rat) ≠ 0 := by grind only
  have hp0 : 0 < c.p_star := c.p_star_pos
  have hp1 : c.p_star < 1 := c.p_star_lt_one
  have hp_nn : 0 ≤ c.p_star := by grind only
  have h1mp_nn : 0 ≤ 1 - c.p_star := by grind only
  have h1mp_ne : 1 - c.p_star ≠ 0 := by grind only
  have heta0 : 0 < c.eta0 := c.h_pos.1
  have hs1 : 0 < c.s1 := c.h_pos.2.1
  have hs2 : 0 < c.s2 := c.h_pos.2.2.1
  have hs1m1 : 0 < c.s1_m1_lo := c.h_pos.2.2.2.1
  have hs2m1 : 0 < c.s2_m1_lo := c.h_pos.2.2.2.2.1
  have hN0hi : 0 < c.N0_hi := c.h_pos.2.2.2.2.2.1
  have hCc0 : 0 < c.C_c := c.h_pos.2.2.2.2.2.2.1
  have hCs0 : 0 < c.C_s := c.h_pos.2.2.2.2.2.2.2.1
  have hphi0 : 0 < c.phi0_lo := c.h_pos.2.2.2.2.2.2.2.2.1
  have hs1_nn : 0 ≤ c.s1 := by grind only
  have hs2_nn : 0 ≤ c.s2 := by grind only
  have hs2m1_nn : 0 ≤ c.s2_m1_lo := by grind only
  have hCs_nn : 0 ≤ c.C_s := by grind only
  have hphi0_nn : 0 ≤ c.phi0_lo := by grind only

  have hphi_m0 : phiApprox c.m0 c.p_star η ≤ phiApprox c.M c.p_star η := by
    unfold phiApprox
    have hf1 := fApprox_mono (m := c.m0) (M := c.M) (by omega) hMm0 η
    have hf2 := fApprox_mono (m := c.m0) (M := c.M) (by omega) hMm0 (-(c.p_star * η) / (1 - c.p_star))
    have hm1 := rat_mul_le_mul_left hf1 hp_nn
    have hm2 := rat_mul_le_mul_left hf2 h1mp_nn
    grind only

  let A_lin := 1 + η / (c.m0 : Rat)
  let B_raw := 1 + (-(c.p_star * η) / (1 - c.p_star)) / (c.m0 : Rat)
  let B_pos := posPart B_raw
  have hA_nn : 0 ≤ A_lin := by
    have hd : 0 ≤ η / (c.m0 : Rat) := rat_div_nonneg hη hm0_pos
    dsimp only [A_lin]; grind only
  have hA_eq : posPart A_lin = A_lin := posPart_of_nonneg hA_nn

  have hhold := holder_two_weighted_rat (m := c.m0) hm0_ge2
    (p1 := c.p_star) (p2 := 1 - c.p_star) (s1 := c.s1) (s2 := c.s2)
    (A := A_lin) (B := B_pos)
    hp_nn h1mp_nn hs1_nn hs2_nn hA_nn (posPart_nonneg _)
  have hrhs_phi : c.p_star * A_lin ^ c.m0 + (1 - c.p_star) * B_pos ^ c.m0 = phiApprox c.m0 c.p_star η := by
    unfold phiApprox fApprox
    dsimp only [A_lin, B_pos, B_raw]
    rw [hA_eq]
  rw [hrhs_phi] at hhold

  let Z := c.C_c + c.C_s * η
  have hZ_nn : 0 ≤ Z := by
    have hm : 0 ≤ c.C_s * η := Rat.mul_nonneg hCs_nn hη
    dsimp only [Z]; grind only
  have hZ_le_lhs : Z ≤ c.p_star * c.s1 ^ (c.m0 - 1) * A_lin + (1 - c.p_star) * c.s2 ^ (c.m0 - 1) * B_pos := by
    have ht1 : c.p_star * c.s1_m1_lo * A_lin ≤ c.p_star * c.s1 ^ (c.m0 - 1) * A_lin :=
      rat_mul_le_mul_right (rat_mul_le_mul_left c.h_s1_m1 hp_nn) hA_nn
    have ht2 : (1 - c.p_star) * c.s2_m1_lo * B_pos ≤ (1 - c.p_star) * c.s2 ^ (c.m0 - 1) * B_pos :=
      rat_mul_le_mul_right (rat_mul_le_mul_left c.h_s2_m1 h1mp_nn) (posPart_nonneg _)
    have ht3 : (1 - c.p_star) * c.s2_m1_lo * B_raw ≤ (1 - c.p_star) * c.s2_m1_lo * B_pos :=
      rat_mul_le_mul_left (le_posPart B_raw) (Rat.mul_nonneg h1mp_nn hs2m1_nn)
    have hlin_id : c.p_star * c.s1_m1_lo * A_lin + (1 - c.p_star) * c.s2_m1_lo * B_raw =
        (c.p_star * c.s1_m1_lo + (1 - c.p_star) * c.s2_m1_lo) +
        ((c.p_star / (c.m0 : Rat)) * (c.s1_m1_lo - c.s2_m1_lo)) * η := by
      dsimp only [A_lin, B_raw]
      grind only
    have hCc' : c.C_c ≤ c.p_star * c.s1_m1_lo + (1 - c.p_star) * c.s2_m1_lo := c.h_Cc
    have hCs' : c.C_s * η ≤ ((c.p_star / (c.m0 : Rat)) * (c.s1_m1_lo - c.s2_m1_lo)) * η :=
      rat_mul_le_mul_right c.h_Cs hη
    dsimp only [Z]
    grind only

  have hZpow : Z ^ c.m0 ≤ c.n_pow_hi * phiApprox c.M c.p_star η := by
    have hp1_le := rat_pow_le_pow hZ_nn hZ_le_lhs c.m0
    have hN0_nn : 0 ≤ c.p_star * c.s1 ^ c.m0 + (1 - c.p_star) * c.s2 ^ c.m0 := by
      have t1 := Rat.mul_nonneg hp_nn (rat_pow_nonneg hs1_nn c.m0)
      have t2 := Rat.mul_nonneg h1mp_nn (rat_pow_nonneg hs2_nn c.m0)
      grind only
    have hN0_le : c.p_star * c.s1 ^ c.m0 + (1 - c.p_star) * c.s2 ^ c.m0 ≤ c.N0_hi := by
      have m1 := rat_mul_le_mul_left c.h_s1_m hp_nn
      have m2 := rat_mul_le_mul_left c.h_s2_m h1mp_nn
      have hN : c.p_star * c.s1_m_hi + (1 - c.p_star) * c.s2_m_hi ≤ c.N0_hi := c.h_N0
      grind only
    have hN0_pow : (c.p_star * c.s1 ^ c.m0 + (1 - c.p_star) * c.s2 ^ c.m0) ^ (c.m0 - 1) ≤ c.n_pow_hi :=
      Rat.le_trans (rat_pow_le_pow hN0_nn hN0_le (c.m0 - 1)) c.h_npow
    have hphi_M_nn : 0 ≤ phiApprox c.M c.p_star η := phiApprox_nonneg c.M hp_nn (by grind only) η
    have hm_phi := rat_mul_le_mul hN0_pow hphi_m0
      (rat_pow_nonneg hN0_nn (c.m0 - 1)) hphi_M_nn
    exact Rat.le_trans hp1_le (Rat.le_trans hhold hm_phi)

  let Z0 := c.C_c + c.C_s * c.eta0
  have hZ0_pos : 0 < Z0 := by
    have hm := Rat.mul_pos hCs0 heta0
    dsimp only [Z0]; grind only
  have hZ0_ne : Z0 ≠ 0 := by grind only
  have hZ0_pow_pos : 0 < Z0 ^ c.m0 := rat_pow_pos hZ0_pos c.m0
  have hnpow_pos : 0 < c.n_pow_hi := by
    have h1 := rat_pow_pos hN0hi (c.m0 - 1)
    have h2 := c.h_npow
    grind only
  have hnpow_nn : 0 ≤ c.n_pow_hi := by grind only
  have hepsB_nn : 0 ≤ 1 - epsBlue := by unfold epsBlue; grind only

  rw [rat_div_pow Z Z0 hZ0_ne c.m0]
  have h1 : c.phi0_lo * c.n_pow_hi ≤ (1 - epsBlue) * Z0 ^ c.m0 :=
    Rat.le_trans c.h_phi0 (rat_mul_le_mul_left c.h_zpow hepsB_nn)
  have hphiM_nn : 0 ≤ phiApprox c.M c.p_star η := phiApprox_nonneg c.M hp_nn (by grind only) η
  have hZpow_nn : 0 ≤ Z ^ c.m0 := rat_pow_nonneg hZ_nn c.m0
  have h2 := rat_mul_le_mul h1 hZpow
    (Rat.mul_nonneg hphi0_nn hnpow_nn)
    (Rat.mul_nonneg hnpow_nn hphiM_nn)
  have hcancel_n : c.n_pow_hi * (c.phi0_lo * Z ^ c.m0) ≤
      c.n_pow_hi * ((1 - epsBlue) * phiApprox c.M c.p_star η * Z0 ^ c.m0) := by
    grind only
  have hle_z0 := rat_le_of_mul_le_mul_left hnpow_pos hcancel_n
  have hdiv := (rat_div_le_iff hZ0_pow_pos).mpr hle_z0
  have hZ0p_ne : Z0 ^ c.m0 ≠ 0 := by grind only
  have hrew : c.phi0_lo * (Z ^ c.m0 / Z0 ^ c.m0) = (c.phi0_lo * Z ^ c.m0) / Z0 ^ c.m0 := by
    grind only
  rw [hrew]; exact hdiv

/-- Step 2 of `KappaCert` soundness: Blue failure forces `(b * η) / (1 - b) < c.c1 - c.k0 * (b / (1 - b))`. -/
theorem kappaCert_step2_eta (c : KappaCert) {b η : Rat}
    (hb0 : 0 < b) (hb1 : b < 1) (hη : 0 ≤ η)
    (hBlue : b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1 < c.mu ^ c.d2) :
    (b * η) / (1 - b) < c.c1 - c.k0 * (b / (1 - b)) := by
  have hwn1 : 1 ≤ c.wn := c.h_nat.1
  have hwn_lt : c.wn < c.m0 * c.wd := c.h_nat.2.2.2.2.2.2
  have hmu0 : 0 < c.mu := c.h_param.2.2.1
  have heta0 : 0 < c.eta0 := c.h_pos.1
  have hCc0 : 0 < c.C_c := c.h_pos.2.2.2.2.2.2.1
  have hCs0 : 0 < c.C_s := c.h_pos.2.2.2.2.2.2.2.1
  have hphi0 : 0 < c.phi0_lo := c.h_pos.2.2.2.2.2.2.2.2.1
  have hr0 : 0 < c.r0 := c.h_pos.2.2.2.2.2.2.2.2.2.1
  have hb_nn : 0 ≤ b := by grind only
  have hmu_nn : 0 ≤ c.mu := by grind only
  have hCs_nn : 0 ≤ c.C_s := by grind only
  have hphi0_nn : 0 ≤ c.phi0_lo := by grind only
  have hr0_nn : 0 ≤ c.r0 := by grind only

  have hphi0_ratio := kappaCert_step1_phi c hη
  let Z := c.C_c + c.C_s * η
  let Z0 := c.C_c + c.C_s * c.eta0
  have hZ_nn : 0 ≤ Z := by
    have hm := Rat.mul_nonneg hCs_nn hη
    dsimp only [Z]; grind only
  have hZ0_pos : 0 < Z0 := by
    have hm := Rat.mul_pos hCs0 heta0
    dsimp only [Z0]; grind only
  have hZ0_ne : Z0 ≠ 0 := by grind only

  let s_tan := (Z - Z0) / Z0
  have hs_tan : 1 + s_tan = Z / Z0 := by dsimp only [s_tan]; grind only
  have hs_tan_nn : 0 ≤ 1 + s_tan := by rw [hs_tan]; exact rat_div_nonneg hZ_nn hZ0_pos
  have hpt1 := power_tangent_convex (p := c.m0 * c.wd) (q := c.wn) hwn1 (by omega) hs_tan_nn
  rw [hs_tan] at hpt1

  have hr0_pt : (c.r0 * posPart (1 + (((c.m0 * c.wd : Nat) : Rat) / (c.wn : Rat)) * s_tan)) ^ c.wn ≤
      ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.wd := by
    rw [rat_mul_pow]
    have hm1 := rat_mul_le_mul c.h_r0 hpt1
      (rat_pow_nonneg hr0_nn c.wn)
      (rat_pow_nonneg (rat_div_nonneg hZ_nn hZ0_pos) (c.m0 * c.wd))
    rw [rat_pow_mul (Z / Z0) c.m0 c.wd, ← rat_mul_pow c.phi0_lo ((Z / Z0) ^ c.m0) c.wd] at hm1
    have hm2 := rat_pow_le_pow
      (Rat.mul_nonneg hphi0_nn (rat_pow_nonneg (rat_div_nonneg hZ_nn hZ0_pos) c.m0))
      hphi0_ratio c.wd
    exact Rat.le_trans hm1 hm2

  have hblue_lower :
      (b * (c.r0 * posPart (1 + (((c.m0 * c.wd : Nat) : Rat) / (c.wn : Rat)) * s_tan))) ^ c.d2 ≤
      b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1 := by
    unfold KappaCert.d1 KappaCert.d2
    rw [rat_mul_pow, Nat.mul_comm c.km c.wn, Nat.mul_comm c.km c.wd,
        rat_pow_mul (c.r0 * _) c.wn c.km, rat_pow_mul ((1 - epsBlue) * _) c.wd c.km]
    have hpow_km := rat_pow_le_pow
      (rat_pow_nonneg (Rat.mul_nonneg hr0_nn (posPart_nonneg _)) c.wn)
      hr0_pt c.km
    exact rat_mul_le_mul_left hpow_km (rat_pow_nonneg hb_nn (c.wn * c.km))

  have hlt_pow :
      (b * (c.r0 * posPart (1 + (((c.m0 * c.wd : Nat) : Rat) / (c.wn : Rat)) * s_tan))) ^ c.d2 <
      c.mu ^ c.d2 := by grind only
  have hlt_base := rat_lt_of_pow_lt_pow
    (Rat.mul_nonneg hb_nn (Rat.mul_nonneg hr0_nn (posPart_nonneg _)))
    hmu_nn hlt_pow
  have hlin_b : b * (c.r0 * (1 + (((c.m0 * c.wd : Nat) : Rat) / (c.wn : Rat)) * s_tan)) < c.mu := by
    have hle_p : b * (c.r0 * (1 + (((c.m0 * c.wd : Nat) : Rat) / (c.wn : Rat)) * s_tan)) ≤
        b * (c.r0 * posPart (1 + (((c.m0 * c.wd : Nat) : Rat) / (c.wn : Rat)) * s_tan)) :=
      rat_mul_le_mul_left (rat_mul_le_mul_left (le_posPart _) hr0_nn) hb_nn
    grind only

  let u := b / (1 - b)
  have h1mb_pos : 0 < 1 - b := by grind only
  have h1mb_ne : 1 - b ≠ 0 := by grind only
  have hu_pos : 0 < u := rat_div_pos hb0 h1mb_pos
  have hu_nn : 0 ≤ u := by grind only
  have hwn_pos : (0 : Rat) < (c.wn : Rat) := by exact_mod_cast (by omega : 0 < c.wn)
  have hwn_ne : (c.wn : Rat) ≠ 0 := by grind only
  have hfac_pos : 0 < ((c.wn : Rat) * Z0) / (1 - b) :=
    rat_div_pos (Rat.mul_pos hwn_pos hZ0_pos) h1mb_pos
  have hm := rat_mul_lt_mul_right hlin_b hfac_pos
  have hZ_sub : Z - Z0 = c.C_s * (η - c.eta0) := by dsimp only [Z, Z0]; grind only
  let K := c.r0 * ((c.m0 * c.wd : Nat) : Rat) * c.C_s
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hm0wd : (0 : Rat) < ((c.m0 * c.wd : Nat) : Rat) := by
      exact_mod_cast (by omega : 0 < c.m0 * c.wd)
    exact Rat.mul_pos (Rat.mul_pos hr0 hm0wd) hCs0
  have hlhs_simp :
      (b * (c.r0 * (1 + (((c.m0 * c.wd : Nat) : Rat) / (c.wn : Rat)) * s_tan))) *
        (((c.wn : Rat) * Z0) / (1 - b)) =
      u * (c.r0 * (c.wn : Rat) * Z0 - K * c.eta0) + K * ((b * η) / (1 - b)) := by
    dsimp only [s_tan, u, K]
    rw [hZ_sub]
    grind only
  have hrhs_simp : c.mu * (((c.wn : Rat) * Z0) / (1 - b)) =
      c.mu * (c.wn : Rat) * Z0 + u * (c.mu * (c.wn : Rat) * Z0) := by
    dsimp only [u]
    grind only
  rw [hlhs_simp, hrhs_simp] at hm
  have hc1_bound : c.mu * (c.wn : Rat) * Z0 ≤ c.c1 * K := c.h_c1
  have hk0_bound : (c.k0 * K) * u ≤ ((c.r0 - c.mu) * (c.wn : Rat) * Z0 - K * c.eta0) * u :=
    rat_mul_le_mul_right c.h_k0 hu_nn
  have hK_ineq : K * ((b * η) / (1 - b)) < K * (c.c1 - c.k0 * u) := by
    grind only
  have hK_nn : 0 ≤ K := by grind only
  exact rat_lt_of_mul_lt_mul_left hK_nn hK_ineq

/-- **General Soundness Theorem of `KappaCert` (`kappaCert_refutes_both_fail`):**
    For any certified `c : KappaCert`, NO rational `b ∈ (0, 1)` and `η ≥ 0` can satisfy both
    the finite-`M` Blue failure inequality and the finite-`M` Red failure inequality! -/
theorem kappaCert_refutes_both_fail (c : KappaCert) {b η : Rat}
    (hb0 : 0 < b) (hb1 : b < 1) (hη : 0 ≤ η)
    (hBlue : b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1 < c.mu ^ c.d2)
    (hRed  : (1 - b) ^ c.d2 * c.p_star ^ c.d1 * fApprox c.M (-(b * η) / (1 - b)) ^ c.d1 ≤
             (c.r_lam + epsPiv) ^ c.d2) :
    False := by
  have hu_eta_lt := kappaCert_step2_eta c hb0 hb1 hη hBlue
  have hwn1 : 1 ≤ c.wn := c.h_nat.1
  have hkm2 : 2 ≤ c.km := c.h_nat.2.2.1
  have hm0_ge2 : 2 ≤ c.m0 := c.h_nat.2.2.2.1
  have hMm0 : c.m0 ≤ c.M := c.h_nat.2.2.2.2.1
  have hwn_lt : c.wn < c.m0 * c.wd := c.h_nat.2.2.2.2.2.2
  have hm0_pos : (0 : Rat) < (c.m0 : Rat) := by exact_mod_cast (by omega : 0 < c.m0)
  have hm0_ne : (c.m0 : Rat) ≠ 0 := by grind only
  have hrlam0 : 0 < c.r_lam := c.h_param.2.2.2.2.2
  have hk0_0 : 0 < c.k0 := c.h_pos.2.2.2.2.2.2.2.2.2.2.2.1
  have hvalu0 : 0 < c.val_u := c.h_pos.2.2.2.2.2.2.2.2.2.2.2.2.1
  have honeu0 : 0 < c.one_plus_u := c.h_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhomid0 : 0 < c.rho_mid := c.h_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpstar_s0 : 0 < c.p_star_short := c.h_pos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hvalu_nn : 0 ≤ c.val_u := by grind only
  have honeu_nn : 0 ≤ c.one_plus_u := by grind only
  have hrhomid_nn : 0 ≤ c.rho_mid := by grind only
  have hpstar_s_nn : 0 ≤ c.p_star_short := by grind only

  let u := b / (1 - b)
  have h1mb_pos : 0 < 1 - b := by grind only
  have h1mb_ne : 1 - b ≠ 0 := by grind only
  have h1mb_nn : 0 ≤ 1 - b := by grind only
  have hu_pos : 0 < u := rat_div_pos hb0 h1mb_pos
  have h1pu_nn : 0 ≤ 1 + u := by grind only
  have h1pu : 1 + u = 1 / (1 - b) := by dsimp only [u]; grind only

  let a_red := 1 - c.c1 / (c.m0 : Rat)
  let gamma_red := c.k0 / (c.m0 : Rat)
  have hared_pos : 0 < a_red := by
    dsimp only [a_red]
    have hc1_lt : c.c1 / (c.m0 : Rat) < 1 := (rat_div_lt_iff hm0_pos).mpr (by
      have h := c.h_ared_pos; grind only)
    grind only
  have hgamma_pos : 0 < gamma_red := rat_div_pos hk0_0 hm0_pos
  have hpos_au : 0 < a_red + gamma_red * u := by
    have hm := Rat.mul_pos hgamma_pos hu_pos
    grind only
  have hau_nn : 0 ≤ a_red + gamma_red * u := by grind only

  have hf_red_lower : (a_red + gamma_red * u) ^ c.m0 ≤ fApprox c.M (-(b * η) / (1 - b)) := by
    have hmono := fApprox_mono (m := c.m0) (M := c.M) (by omega) hMm0 (-(b * η) / (1 - b))
    have hneg : -(c.c1 - c.k0 * u) ≤ -(b * η) / (1 - b) := by
      have h1 : -(b * η) / (1 - b) = -((b * η) / (1 - b)) := by grind only
      change (b * η) / (1 - b) < c.c1 - c.k0 * u at hu_eta_lt
      grind only
    have hd := rat_div_le_div_right hneg hm0_pos
    have harg : a_red + gamma_red * u ≤ 1 + (-(b * η) / (1 - b)) / (c.m0 : Rat) := by
      dsimp only [a_red, gamma_red]
      grind only
    have hp_le : a_red + gamma_red * u ≤ posPart (1 + (-(b * η) / (1 - b)) / (c.m0 : Rat)) :=
      Rat.le_trans harg (le_posPart _)
    have hpow := rat_pow_le_pow hau_nn hp_le c.m0
    unfold fApprox at hmono
    exact Rat.le_trans hpow hmono

  let P_exp : Rat := ((c.m0 * c.wd : Nat) : Rat)
  let Q_exp : Rat := (c.wn : Rat)
  have hPQ_pos : 0 < P_exp - Q_exp := by
    dsimp only [P_exp, Q_exp]
    have hcast : (c.wn : Rat) < ((c.m0 * c.wd : Nat) : Rat) := by exact_mod_cast hwn_lt
    grind only
  let denom_u := (P_exp - Q_exp) * gamma_red
  have hdenom_pos : 0 < denom_u := Rat.mul_pos hPQ_pos hgamma_pos
  have hdenom_ne : denom_u ≠ 0 := by grind only
  let num_u := Q_exp * a_red - P_exp * gamma_red
  have hnum_pos : 0 < num_u := by
    dsimp only [num_u, P_exp, Q_exp, a_red, gamma_red]
    have h := c.h_ustar_pos
    grind only
  let u_star := num_u / denom_u
  have hustar_pos : 0 < u_star := rat_div_pos hnum_pos hdenom_pos
  have h1pustar_pos : 0 < 1 + u_star := by grind only
  have h1pustar_nn : 0 ≤ 1 + u_star := by grind only
  have h1us_ne : 1 + u_star ≠ 0 := by grind only
  have hau_star_pos : 0 < a_red + gamma_red * u_star := by
    have hm := Rat.mul_pos hgamma_pos hustar_pos
    grind only
  have haus_nn : 0 ≤ a_red + gamma_red * u_star := by grind only
  have haus_ne : a_red + gamma_red * u_star ≠ 0 := by grind only

  let τ := (u - u_star) / (1 + u_star)
  have h1pτ : 1 + τ = (1 + u) / (1 + u_star) := by dsimp only [τ]; grind only
  have h1pτ_nn : 0 ≤ 1 + τ := by
    rw [h1pτ]; exact rat_div_nonneg h1pu_nn h1pustar_pos
  have hP_ne : P_exp ≠ 0 := by
    dsimp only [P_exp]; exact_mod_cast (by omega : c.m0 * c.wd ≠ 0)
  have hau_ratio : 1 + (Q_exp / P_exp) * τ = (a_red + gamma_red * u) / (a_red + gamma_red * u_star) := by
    dsimp only [τ, u_star, num_u, denom_u]
    have hgamma_ne : gamma_red ≠ 0 := by grind only
    have hPQ_ne : P_exp - Q_exp ≠ 0 := by grind only
    grind only

  have hpt2 := power_tangent_concave (p := c.m0 * c.wd) (q := c.wn) hwn1 (by omega) h1pτ_nn
  change (1 + τ) ^ c.wn ≤ (1 + (Q_exp / P_exp) * τ) ^ (c.m0 * c.wd) at hpt2
  rw [h1pτ, hau_ratio,
      rat_div_pow (1 + u) (1 + u_star) h1us_ne c.wn,
      rat_div_pow (a_red + gamma_red * u) (a_red + gamma_red * u_star) haus_ne (c.m0 * c.wd)] at hpt2

  have hvalu_le : c.val_u ≤ a_red + gamma_red * u_star := by
    apply rat_le_of_mul_le_mul_right hPQ_pos
    have hEq : (a_red + gamma_red * u_star) * (P_exp - Q_exp) =
        (P_exp - Q_exp) * a_red + num_u := by
      dsimp only [u_star, denom_u]
      have hgamma_ne : gamma_red ≠ 0 := by grind only
      have hPQ_ne : P_exp - Q_exp ≠ 0 := by grind only
      grind only
    rw [hEq]; exact c.h_valu

  have honeu_ge : 1 + u_star ≤ c.one_plus_u := by
    apply rat_le_of_mul_le_mul_right hdenom_pos
    have hEq : (1 + u_star) * denom_u = denom_u + num_u := by
      dsimp only [u_star]; grind only
    rw [hEq]; exact c.h_oneu

  have hred_block :
      (c.p_star_short * c.rho_mid) ^ c.wd ≤
        c.one_plus_u ^ c.wn * ((1 - b) ^ c.wn * c.p_star ^ c.wd *
          fApprox c.M (-(b * η) / (1 - b)) ^ c.wd) := by
    have h1pus_wn_pos : 0 < (1 + u_star) ^ c.wn := rat_pow_pos h1pustar_pos c.wn
    have haus_pow_pos : 0 < (a_red + gamma_red * u_star) ^ (c.m0 * c.wd) :=
      rat_pow_pos hau_star_pos (c.m0 * c.wd)
    have haus_pow_ne : (a_red + gamma_red * u_star) ^ (c.m0 * c.wd) ≠ 0 := by grind only
    have hm1 := (rat_div_le_iff h1pus_wn_pos).mp hpt2
    have hrew_m1 : ((a_red + gamma_red * u) ^ (c.m0 * c.wd) /
        (a_red + gamma_red * u_star) ^ (c.m0 * c.wd)) * (1 + u_star) ^ c.wn =
        ((a_red + gamma_red * u) ^ (c.m0 * c.wd) * (1 + u_star) ^ c.wn) /
        (a_red + gamma_red * u_star) ^ (c.m0 * c.wd) := by
      grind only
    rw [hrew_m1] at hm1
    have hm2 := (rat_le_div_iff haus_pow_pos).mp hm1
    have hrho_le : c.rho_mid ^ c.wd ≤ (a_red + gamma_red * u_star) ^ (c.m0 * c.wd) := by
      rw [rat_pow_mul (a_red + gamma_red * u_star) c.m0 c.wd]
      have hv1 := rat_pow_le_pow hvalu_nn hvalu_le c.m0
      have hv2 : c.rho_mid ≤ (a_red + gamma_red * u_star) ^ c.m0 := Rat.le_trans c.h_rhomid hv1
      exact rat_pow_le_pow hrhomid_nn hv2 c.wd
    have hone_le : (1 + u_star) ^ c.wn ≤ c.one_plus_u ^ c.wn :=
      rat_pow_le_pow h1pustar_nn honeu_ge c.wn
    have hf_wd : (a_red + gamma_red * u) ^ (c.m0 * c.wd) ≤ fApprox c.M (-(b * η) / (1 - b)) ^ c.wd := by
      rw [rat_pow_mul (a_red + gamma_red * u) c.m0 c.wd]
      exact rat_pow_le_pow (rat_pow_nonneg hau_nn c.m0) hf_red_lower c.wd
    have hchain1 : (1 + u) ^ c.wn * c.rho_mid ^ c.wd ≤
        fApprox c.M (-(b * η) / (1 - b)) ^ c.wd * c.one_plus_u ^ c.wn := by
      have h1pu_wn_nn : 0 ≤ (1 + u) ^ c.wn := rat_pow_nonneg h1pu_nn c.wn
      have l1 := rat_mul_le_mul_left hrho_le h1pu_wn_nn
      have r1 := rat_mul_le_mul hf_wd hone_le
        (rat_pow_nonneg hau_nn (c.m0 * c.wd))
        (rat_pow_nonneg honeu_nn c.wn)
      exact Rat.le_trans l1 (Rat.le_trans hm2 r1)
    have hprod_one : (1 + u) * (1 - b) = 1 := by rw [h1pu]; grind only
    have hpow_one : (1 + u) ^ c.wn * (1 - b) ^ c.wn = 1 := by
      rw [← rat_mul_pow, hprod_one, rat_one_pow]
    have hm_1mb := rat_mul_le_mul_left hchain1 (rat_pow_nonneg h1mb_nn c.wn)
    have hsimp_lhs : (1 - b) ^ c.wn * ((1 + u) ^ c.wn * c.rho_mid ^ c.wd) = c.rho_mid ^ c.wd := by
      have hcomm : (1 - b) ^ c.wn * ((1 + u) ^ c.wn * c.rho_mid ^ c.wd) =
          ((1 + u) ^ c.wn * (1 - b) ^ c.wn) * c.rho_mid ^ c.wd := by grind only
      rw [hcomm, hpow_one]; grind only
    rw [hsimp_lhs] at hm_1mb
    have hp_pow : c.p_star_short ^ c.wd ≤ c.p_star ^ c.wd :=
      rat_pow_le_pow hpstar_s_nn c.h_pstar_short c.wd
    have hm_fin := rat_mul_le_mul hp_pow hm_1mb
      (rat_pow_nonneg hpstar_s_nn c.wd)
      (Rat.mul_nonneg (rat_pow_nonneg h1mb_nn c.wn)
        (Rat.mul_nonneg (rat_pow_nonneg (fApprox_nonneg _ _) c.wd)
          (rat_pow_nonneg honeu_nn c.wn)))
    rw [← rat_mul_pow c.p_star_short c.rho_mid c.wd] at hm_fin
    have hrhs_comm : c.p_star ^ c.wd * ((1 - b) ^ c.wn * (fApprox c.M (-(b * η) / (1 - b)) ^ c.wd * c.one_plus_u ^ c.wn)) =
        c.one_plus_u ^ c.wn * ((1 - b) ^ c.wn * c.p_star ^ c.wd * fApprox c.M (-(b * η) / (1 - b)) ^ c.wd) := by
      grind only
    rw [← hrhs_comm]; exact hm_fin

  have hepsP_nn : 0 ≤ epsPiv := by unfold epsPiv; grind only
  have hrlam_eps_nn : 0 ≤ c.r_lam + epsPiv := by grind only
  have hstrict_km :
      ((c.r_lam + epsPiv) ^ c.d2) * (c.one_plus_u ^ c.d2) <
        ((c.p_star_short * c.rho_mid) ^ c.wd) ^ c.km := by
    have hfin_km := rat_pow_lt_pow
      (rat_pow_nonneg (Rat.mul_nonneg hrlam_eps_nn honeu_nn) c.wn)
      c.h_final (by omega : 1 ≤ c.km)
    unfold KappaCert.d2
    rw [← rat_mul_pow (c.r_lam + epsPiv) c.one_plus_u (c.km * c.wn),
        Nat.mul_comm c.km c.wn, rat_pow_mul ((c.r_lam + epsPiv) * c.one_plus_u) c.wn c.km]
    exact hfin_km

  have hupper_km :
      ((c.p_star_short * c.rho_mid) ^ c.wd) ^ c.km ≤
        ((c.r_lam + epsPiv) ^ c.d2) * (c.one_plus_u ^ c.d2) := by
    have hb_km := rat_pow_le_pow
      (rat_pow_nonneg (Rat.mul_nonneg hpstar_s_nn hrhomid_nn) c.wd)
      hred_block c.km
    have hrhs_eq :
        (c.one_plus_u ^ c.wn * ((1 - b) ^ c.wn * c.p_star ^ c.wd *
          fApprox c.M (-(b * η) / (1 - b)) ^ c.wd)) ^ c.km =
        c.one_plus_u ^ c.d2 * ((1 - b) ^ c.d2 * c.p_star ^ c.d1 *
          fApprox c.M (-(b * η) / (1 - b)) ^ c.d1) := by
      unfold KappaCert.d1 KappaCert.d2
      rw [rat_mul_pow, rat_mul_pow, rat_mul_pow,
          ← rat_pow_mul c.one_plus_u c.wn c.km,
          ← rat_pow_mul (1 - b) c.wn c.km,
          ← rat_pow_mul c.p_star c.wd c.km,
          ← rat_pow_mul (fApprox c.M _) c.wd c.km,
          Nat.mul_comm c.wn c.km, Nat.mul_comm c.wd c.km]
    rw [hrhs_eq] at hb_km
    have hm_red := rat_mul_le_mul_left hRed (rat_pow_nonneg honeu_nn c.d2)
    have hcomm : c.one_plus_u ^ c.d2 * (c.r_lam + epsPiv) ^ c.d2 =
        (c.r_lam + epsPiv) ^ c.d2 * c.one_plus_u ^ c.d2 := by grind only
    exact Rat.le_trans hb_km (by rw [← hcomm]; exact hm_red)

  grind only

/-! ## Pure-Kernel `Nat` `decide` Bridges for Rational Certificate Inequalities -/

theorem rat_div_pos_of_nat (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (0 : Rat) < (a : Rat) / (b : Rat) :=
  rat_div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)

theorem rat_pow_one_eq (q : Rat) : q ^ 1 = q := by
  rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]

theorem rat_div_pow_le_of_nat (ln ld le_exp rn rd re_exp : Nat)
    (hld : 0 < ld) (hrd : 0 < rd)
    (hnat : ln ^ le_exp * rd ^ re_exp ≤ rn ^ re_exp * ld ^ le_exp) :
    ((ln : Rat) / (ld : Rat)) ^ le_exp ≤ ((rn : Rat) / (rd : Rat)) ^ re_exp := by
  have hrat : ((ln : Rat) ^ le_exp) * ((rd : Rat) ^ re_exp) ≤
      ((rn : Rat) ^ re_exp) * ((ld : Rat) ^ le_exp) := by exact_mod_cast hnat
  have hld_r : (0 : Rat) < (ld : Rat) := by exact_mod_cast hld
  have hrd_r : (0 : Rat) < (rd : Rat) := by exact_mod_cast hrd
  have hld_ne : (ld : Rat) ≠ 0 := by grind only
  have hrd_ne : (rd : Rat) ≠ 0 := by grind only
  rw [rat_div_pow (ln : Rat) (ld : Rat) hld_ne le_exp,
      rat_div_pow (rn : Rat) (rd : Rat) hrd_ne re_exp]
  have hld_pos : (0 : Rat) < (ld : Rat) ^ le_exp := rat_pow_pos hld_r le_exp
  have hrd_pos : (0 : Rat) < (rd : Rat) ^ re_exp := rat_pow_pos hrd_r re_exp
  rw [rat_div_le_iff hld_pos]
  apply rat_le_of_mul_le_mul_right hrd_pos
  have hrdp_ne : (rd : Rat) ^ re_exp ≠ 0 := by grind only
  have hEq0 := rat_div_mul_cancel (a := (rn : Rat) ^ re_exp) hrdp_ne
  have hEq : (((rn : Rat) ^ re_exp / (rd : Rat) ^ re_exp) * (ld : Rat) ^ le_exp) * (rd : Rat) ^ re_exp =
      ((rn : Rat) ^ re_exp) * ((ld : Rat) ^ le_exp) := by
    calc (((rn : Rat) ^ re_exp / (rd : Rat) ^ re_exp) * (ld : Rat) ^ le_exp) * (rd : Rat) ^ re_exp
        = (((rn : Rat) ^ re_exp / (rd : Rat) ^ re_exp) * (rd : Rat) ^ re_exp) * (ld : Rat) ^ le_exp := by
          rw [Rat.mul_assoc, Rat.mul_comm ((ld : Rat) ^ le_exp), ← Rat.mul_assoc]
      _ = ((rn : Rat) ^ re_exp) * ((ld : Rat) ^ le_exp) := by rw [hEq0]
  rw [hEq]; exact hrat

theorem rat_div_le_pow_of_nat (ln ld rn rd re_exp : Nat)
    (hld : 0 < ld) (hrd : 0 < rd)
    (hnat : ln ^ 1 * rd ^ re_exp ≤ rn ^ re_exp * ld ^ 1) :
    (ln : Rat) / (ld : Rat) ≤ ((rn : Rat) / (rd : Rat)) ^ re_exp := by
  have h := rat_div_pow_le_of_nat ln ld 1 rn rd re_exp hld hrd hnat
  rw [rat_pow_one_eq] at h
  exact h

theorem rat_div_pow_le_rat_of_nat (ln ld le_exp rn rd : Nat)
    (hld : 0 < ld) (hrd : 0 < rd)
    (hnat : ln ^ le_exp * rd ^ 1 ≤ rn ^ 1 * ld ^ le_exp) :
    ((ln : Rat) / (ld : Rat)) ^ le_exp ≤ (rn : Rat) / (rd : Rat) := by
  have h := rat_div_pow_le_of_nat ln ld le_exp rn rd 1 hld hrd hnat
  rw [rat_pow_one_eq] at h
  exact h

theorem rat_div_pow_lt_of_nat (ln ld le_exp rn rd re_exp : Nat)
    (hld : 0 < ld) (hrd : 0 < rd)
    (hnat : ln ^ le_exp * rd ^ re_exp < rn ^ re_exp * ld ^ le_exp) :
    ((ln : Rat) / (ld : Rat)) ^ le_exp < ((rn : Rat) / (rd : Rat)) ^ re_exp := by
  have hrat : ((ln : Rat) ^ le_exp) * ((rd : Rat) ^ re_exp) <
      ((rn : Rat) ^ re_exp) * ((ld : Rat) ^ le_exp) := by exact_mod_cast hnat
  have hld_r : (0 : Rat) < (ld : Rat) := by exact_mod_cast hld
  have hrd_r : (0 : Rat) < (rd : Rat) := by exact_mod_cast hrd
  have hld_ne : (ld : Rat) ≠ 0 := by grind only
  have hrd_ne : (rd : Rat) ≠ 0 := by grind only
  rw [rat_div_pow (ln : Rat) (ld : Rat) hld_ne le_exp,
      rat_div_pow (rn : Rat) (rd : Rat) hrd_ne re_exp]
  have hld_pos : (0 : Rat) < (ld : Rat) ^ le_exp := rat_pow_pos hld_r le_exp
  have hrd_pos : (0 : Rat) < (rd : Rat) ^ re_exp := rat_pow_pos hrd_r re_exp
  rw [rat_div_lt_iff hld_pos]
  exact Classical.byContradiction fun hnot => by
    have hle : ((rn : Rat) ^ re_exp / (rd : Rat) ^ re_exp) * (ld : Rat) ^ le_exp ≤ (ln : Rat) ^ le_exp := by
      grind only
    have hrdp_nn : (0 : Rat) ≤ (rd : Rat) ^ re_exp := by grind only
    have hm := rat_mul_le_mul_right hle hrdp_nn
    have hrdp_ne : (rd : Rat) ^ re_exp ≠ 0 := by grind only
    have hEq0 := rat_div_mul_cancel (a := (rn : Rat) ^ re_exp) hrdp_ne
    have hEq : (((rn : Rat) ^ re_exp / (rd : Rat) ^ re_exp) * (ld : Rat) ^ le_exp) * (rd : Rat) ^ re_exp =
        ((rn : Rat) ^ re_exp) * ((ld : Rat) ^ le_exp) := by
      calc (((rn : Rat) ^ re_exp / (rd : Rat) ^ re_exp) * (ld : Rat) ^ le_exp) * (rd : Rat) ^ re_exp
          = (((rn : Rat) ^ re_exp / (rd : Rat) ^ re_exp) * (rd : Rat) ^ re_exp) * (ld : Rat) ^ le_exp := by
            rw [Rat.mul_assoc, Rat.mul_comm ((ld : Rat) ^ le_exp), ← Rat.mul_assoc]
        _ = ((rn : Rat) ^ re_exp) * ((ld : Rat) ^ le_exp) := by rw [hEq0]
    rw [hEq] at hm
    grind only

/-! ## Certified Parameter Witnesses for All 10 Applications in Kim & Liu (`arXiv:2612.22375`) -/

set_option exponentiation.threshold 8192

def cor4_5_cert : KappaCert where
  p := ((1 : Rat) / (2 : Rat))
  mu := ((19 : Rat) / (40 : Rat))
  lam := ((1 : Rat) / (5 : Rat))
  wn := 1
  wd := 1
  km := 1000000
  m0 := 1024
  p0 := 256
  eta0 := ((113 : Rat) / (200 : Rat))
  s1 := ((204913 : Rat) / (204800 : Rat))
  s2 := ((4997241 : Rat) / (5000000 : Rat))
  s1_m1_lo := ((2197754443 : Rat) / (1250000000 : Rat))
  s1_m_hi := ((17591736571 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((5685606993 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((1420617419 : Rat) / (2500000000 : Rat))
  N0_hi := ((2327418243 : Rat) / (2000000000 : Rat))
  C_c := ((2908452343 : Rat) / (2500000000 : Rat))
  C_s := ((5808791 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((10635789001195610414663239566211966795682460381455775942692926222515370177639 : Rat) / (400000000 : Rat))
  n_pow_hi := ((57121625340084189584867280245203584491716442469339102746743718913530719335527 : Rat) / (2500000000 : Rat))
  phi0_lo := ((581860847 : Rat) / (500000000 : Rat))
  r0 := ((3636623 : Rat) / (3125000 : Rat))
  c1 := ((79855363 : Rat) / (100000000 : Rat))
  k0 := ((14821281 : Rat) / (25000000 : Rat))
  val_u := ((199923479 : Rat) / (200000000 : Rat))
  one_plus_u := ((84305921 : Rat) / (50000000 : Rat))
  rho_mid := ((67579703 : Rat) / (100000000 : Rat))
  r_lam := ((20000040000001 : Rat) / (100000000000000 : Rat))
  p_star_short := ((499999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 113 200 (by decide) (by decide), rat_div_pos_of_nat 204913 204800 (by decide) (by decide), rat_div_pos_of_nat 4997241 5000000 (by decide) (by decide), rat_div_pos_of_nat 2197754443 1250000000 (by decide) (by decide), rat_div_pos_of_nat 5685606993 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2327418243 2000000000 (by decide) (by decide), rat_div_pos_of_nat 2908452343 2500000000 (by decide) (by decide), rat_div_pos_of_nat 5808791 10000000000 (by decide) (by decide), rat_div_pos_of_nat 581860847 500000000 (by decide) (by decide), rat_div_pos_of_nat 3636623 3125000 (by decide) (by decide), rat_div_pos_of_nat 79855363 100000000 (by decide) (by decide), rat_div_pos_of_nat 14821281 25000000 (by decide) (by decide), rat_div_pos_of_nat 199923479 200000000 (by decide) (by decide), rat_div_pos_of_nat 84305921 50000000 (by decide) (by decide), rat_div_pos_of_nat 67579703 100000000 (by decide) (by decide), rat_div_pos_of_nat 499999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 2197754443 1250000000 204913 204800 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 204913 204800 1024 17591736571 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 5685606993 10000000000 4997241 5000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 4997241 5000000 1024 1420617419 2500000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((2908452343 : Rat) / (2500000000 : Rat)) + ((5808791 : Rat) / (10000000000 : Rat)) * ((113 : Rat) / (200 : Rat)) = (2327418267783 : Rat) / (2000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 10635789001195610414663239566211966795682460381455775942692926222515370177639 400000000 2327418267783 2000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 2327418243 2000000000 1023 57121625340084189584867280245203584491716442469339102746743718913530719335527 2500000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 3636623 3125000 1 581860847 500000000 1 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 67579703 100000000 199923479 200000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 1 5 1 20000040000001 100000000000000 1 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((1 : Rat) / (2 : Rat)) - 1 / (((1000000 * 1 : Nat) : Rat))) = (500001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 500001 1000000 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((20000040000001 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((84305921 : Rat) / (50000000 : Rat)) = (16861217922369327365131 : Rat) / (50000000000000000000000 : Rat) := by grind only
    have heqR : ((499999 : Rat) / (1000000 : Rat)) * ((67579703 : Rat) / (100000000 : Rat)) = (33789783920297 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 16861217922369327365131 50000000000000000000000 1 33789783920297 100000000000000 1 (by decide) (by decide) (by decide))

def lem4_7_cert : KappaCert where
  p := ((5 : Rat) / (7 : Rat))
  mu := ((387 : Rat) / (2000 : Rat))
  lam := ((609 : Rat) / (1250 : Rat))
  wn := 3
  wd := 2
  km := 333334
  m0 := 1024
  p0 := 256
  eta0 := ((113 : Rat) / (250 : Rat))
  s1 := ((256113 : Rat) / (256000 : Rat))
  s2 := ((2497241 : Rat) / (2500000 : Rat))
  s1_m1_lo := ((15706019643 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((15712952379 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((1615802409 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((161401921 : Rat) / (500000000 : Rat))
  N0_hi := ((12145821621 : Rat) / (10000000000 : Rat))
  C_c := ((12141888647 : Rat) / (10000000000 : Rat))
  C_s := ((8701449 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((177430034357054037180557101106637070685649222812066783630382526794352485836795238060961565132451 : Rat) / (625000000 : Rat))
  n_pow_hi := ((584328764255475072817031952141203454545286952996193191603711282686357699254334681430821554241901 : Rat) / (2500000000 : Rat))
  phi0_lo := ((12145903297 : Rat) / (10000000000 : Rat))
  r0 := ((22767517 : Rat) / (20000000 : Rat))
  c1 := ((34755371 : Rat) / (100000000 : Rat))
  k0 := ((12451323 : Rat) / (10000000 : Rat))
  val_u := ((1999818707 : Rat) / (2000000000 : Rat))
  one_plus_u := ((60229103 : Rat) / (50000000 : Rat))
  rho_mid := ((18227037 : Rat) / (20000000 : Rat))
  r_lam := ((12383280696007 : Rat) / (20000000000000 : Rat))
  p_star_short := ((71428471 : Rat) / (100000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 113 250 (by decide) (by decide), rat_div_pos_of_nat 256113 256000 (by decide) (by decide), rat_div_pos_of_nat 2497241 2500000 (by decide) (by decide), rat_div_pos_of_nat 15706019643 10000000000 (by decide) (by decide), rat_div_pos_of_nat 1615802409 5000000000 (by decide) (by decide), rat_div_pos_of_nat 12145821621 10000000000 (by decide) (by decide), rat_div_pos_of_nat 12141888647 10000000000 (by decide) (by decide), rat_div_pos_of_nat 8701449 10000000000 (by decide) (by decide), rat_div_pos_of_nat 12145903297 10000000000 (by decide) (by decide), rat_div_pos_of_nat 22767517 20000000 (by decide) (by decide), rat_div_pos_of_nat 34755371 100000000 (by decide) (by decide), rat_div_pos_of_nat 12451323 10000000 (by decide) (by decide), rat_div_pos_of_nat 1999818707 2000000000 (by decide) (by decide), rat_div_pos_of_nat 60229103 50000000 (by decide) (by decide), rat_div_pos_of_nat 18227037 20000000 (by decide) (by decide), rat_div_pos_of_nat 71428471 100000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 15706019643 10000000000 256113 256000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 256113 256000 1024 15712952379 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 1615802409 5000000000 2497241 2500000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 2497241 2500000 1024 161401921 500000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((12141888647 : Rat) / (10000000000 : Rat)) + ((8701449 : Rat) / (10000000000 : Rat)) * ((113 : Rat) / (250 : Rat)) = (3036455425487 : Rat) / (2500000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 177430034357054037180557101106637070685649222812066783630382526794352485836795238060961565132451 625000000 3036455425487 2500000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 12145821621 10000000000 1023 584328764255475072817031952141203454545286952996193191603711282686357699254334681430821554241901 2500000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 22767517 20000000 3 12145903297 10000000000 2 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 18227037 20000000 1999818707 2000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 609 1250 2 12383280696007 20000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((5 : Rat) / (7 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (2000011 : Rat) / (7000014 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 2000011 7000014 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((12383280696007 : Rat) / (20000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((60229103 : Rat) / (50000000 : Rat)) = (37291694425885924815153 : Rat) / (50000000000000000000000 : Rat) := by grind only
    have heqR : ((71428471 : Rat) / (100000000 : Rat)) * ((18227037 : Rat) / (20000000 : Rat)) = (1301929383770427 : Rat) / (2000000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 37291694425885924815153 50000000000000000000000 3 1301929383770427 2000000000000000 2 (by decide) (by decide) (by decide))

def thm1_1_cert : KappaCert where
  p := ((1 : Rat) / (2 : Rat))
  mu := ((7 : Rat) / (15 : Rat))
  lam := ((2 : Rat) / (7 : Rat))
  wn := 6
  wd := 11
  km := 166667
  m0 := 1024
  p0 := 256
  eta0 := ((453 : Rat) / (1000 : Rat))
  s1 := ((1024453 : Rat) / (1024000 : Rat))
  s2 := ((1249447 : Rat) / (1250000 : Rat))
  s1_m1_lo := ((3930427807 : Rat) / (2500000000 : Rat))
  s1_m_hi := ((3932166561 : Rat) / (2500000000 : Rat))
  s2_m1_lo := ((6359245599 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((6356432269 : Rat) / (10000000000 : Rat))
  N0_hi := ((2208507977 : Rat) / (2000000000 : Rat))
  C_c := ((11040469051 : Rat) / (10000000000 : Rat))
  C_s := ((4571507 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((50663404612906932039468756351106319240638310667900809 : Rat) / (400000000 : Rat))
  n_pow_hi := ((229399800666729410603656620322622332435637545817572579 : Rat) / (2000000000 : Rat))
  phi0_lo := ((552129943 : Rat) / (500000000 : Rat))
  r0 := ((119939759 : Rat) / (100000000 : Rat))
  c1 := ((50062417 : Rat) / (100000000 : Rat))
  k0 := ((16652443 : Rat) / (50000000 : Rat))
  val_u := ((4998591933 : Rat) / (5000000000 : Rat))
  one_plus_u := ((40932503 : Rat) / (25000000 : Rat))
  rho_mid := ((3747261 : Rat) / (5000000 : Rat))
  r_lam := ((2011744316009 : Rat) / (20000000000000 : Rat))
  p_star_short := ((499999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 453 1000 (by decide) (by decide), rat_div_pos_of_nat 1024453 1024000 (by decide) (by decide), rat_div_pos_of_nat 1249447 1250000 (by decide) (by decide), rat_div_pos_of_nat 3930427807 2500000000 (by decide) (by decide), rat_div_pos_of_nat 6359245599 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2208507977 2000000000 (by decide) (by decide), rat_div_pos_of_nat 11040469051 10000000000 (by decide) (by decide), rat_div_pos_of_nat 4571507 10000000000 (by decide) (by decide), rat_div_pos_of_nat 552129943 500000000 (by decide) (by decide), rat_div_pos_of_nat 119939759 100000000 (by decide) (by decide), rat_div_pos_of_nat 50062417 100000000 (by decide) (by decide), rat_div_pos_of_nat 16652443 50000000 (by decide) (by decide), rat_div_pos_of_nat 4998591933 5000000000 (by decide) (by decide), rat_div_pos_of_nat 40932503 25000000 (by decide) (by decide), rat_div_pos_of_nat 3747261 5000000 (by decide) (by decide), rat_div_pos_of_nat 499999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3930427807 2500000000 1024453 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024453 1024000 1024 3932166561 2500000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 6359245599 10000000000 1249447 1250000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 1249447 1250000 1024 6356432269 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((11040469051 : Rat) / (10000000000 : Rat)) + ((4571507 : Rat) / (10000000000 : Rat)) * ((453 : Rat) / (1000 : Rat)) = (11042539943671 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 50663404612906932039468756351106319240638310667900809 400000000 11042539943671 10000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 2208507977 2000000000 1023 229399800666729410603656620322622332435637545817572579 2000000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 119939759 100000000 6 552129943 500000000 11 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 3747261 5000000 4998591933 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 2 7 11 2011744316009 20000000000000 6 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((1 : Rat) / (2 : Rat)) - 1 / (((166667 * 6 : Nat) : Rat))) = (250001 : Rat) / (500001 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 250001 500001 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((2011744316009 : Rat) / (20000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((40932503 : Rat) / (25000000 : Rat)) = (4117286512513607958853 : Rat) / (25000000000000000000000 : Rat) := by grind only
    have heqR : ((499999 : Rat) / (1000000 : Rat)) * ((3747261 : Rat) / (5000000 : Rat)) = (1873626752739 : Rat) / (5000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 4117286512513607958853 25000000000000000000000 6 1873626752739 5000000000000 11 (by decide) (by decide) (by decide))

def r3_s1_cert : KappaCert where
  p := ((59 : Rat) / (100 : Rat))
  mu := ((31 : Rat) / (100 : Rat))
  lam := ((21 : Rat) / (100 : Rat))
  wn := 239
  wd := 100
  km := 4185
  m0 := 1024
  p0 := 256
  eta0 := ((683 : Rat) / (1000 : Rat))
  s1 := ((1024683 : Rat) / (1024000 : Rat))
  s2 := ((9990401 : Rat) / (10000000 : Rat))
  s1_m1_lo := ((247254777 : Rat) / (125000000 : Rat))
  s1_m_hi := ((19793575521 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((1871964867 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((3740335937 : Rat) / (10000000000 : Rat))
  N0_hi := ((6605865621 : Rat) / (5000000000 : Rat))
  C_c := ((1650677579 : Rat) / (1250000000 : Rat))
  C_s := ((9239737 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((2278339661617214727081092239823038075431883513069788516281634946881209488692909630838344616892590977969953385315648375853273876411139 : Rat) / (312500000 : Rat))
  n_pow_hi := ((13795718960245287971205814761802100902990321466105751798487525397817402809898669697009993069301479984399656913533081849417691797104579 : Rat) / (2500000000 : Rat))
  phi0_lo := ((13211863421 : Rat) / (10000000000 : Rat))
  r0 := ((28089999 : Rat) / (25000000 : Rat))
  c1 := ((92076341 : Rat) / (100000000 : Rat))
  k0 := ((173355827 : Rat) / (100000000 : Rat))
  val_u := ((4998706347 : Rat) / (5000000000 : Rat))
  one_plus_u := ((68915527 : Rat) / (50000000 : Rat))
  rho_mid := ((76722557 : Rat) / (100000000 : Rat))
  r_lam := ((3253049207217 : Rat) / (6250000000000 : Rat))
  p_star_short := ((589999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 683 1000 (by decide) (by decide), rat_div_pos_of_nat 1024683 1024000 (by decide) (by decide), rat_div_pos_of_nat 9990401 10000000 (by decide) (by decide), rat_div_pos_of_nat 247254777 125000000 (by decide) (by decide), rat_div_pos_of_nat 1871964867 5000000000 (by decide) (by decide), rat_div_pos_of_nat 6605865621 5000000000 (by decide) (by decide), rat_div_pos_of_nat 1650677579 1250000000 (by decide) (by decide), rat_div_pos_of_nat 9239737 10000000000 (by decide) (by decide), rat_div_pos_of_nat 13211863421 10000000000 (by decide) (by decide), rat_div_pos_of_nat 28089999 25000000 (by decide) (by decide), rat_div_pos_of_nat 92076341 100000000 (by decide) (by decide), rat_div_pos_of_nat 173355827 100000000 (by decide) (by decide), rat_div_pos_of_nat 4998706347 5000000000 (by decide) (by decide), rat_div_pos_of_nat 68915527 50000000 (by decide) (by decide), rat_div_pos_of_nat 76722557 100000000 (by decide) (by decide), rat_div_pos_of_nat 589999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 247254777 125000000 1024683 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024683 1024000 1024 19793575521 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 1871964867 5000000000 9990401 10000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 9990401 10000000 1024 3740335937 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((1650677579 : Rat) / (1250000000 : Rat)) + ((9239737 : Rat) / (10000000000 : Rat)) * ((683 : Rat) / (1000 : Rat)) = (13211731372371 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 2278339661617214727081092239823038075431883513069788516281634946881209488692909630838344616892590977969953385315648375853273876411139 312500000 13211731372371 10000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 6605865621 5000000000 1023 13795718960245287971205814761802100902990321466105751798487525397817402809898669697009993069301479984399656913533081849417691797104579 2500000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 28089999 25000000 239 13211863421 10000000000 100 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 76722557 100000000 4998706347 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 21 100 100 3253049207217 6250000000000 239 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((59 : Rat) / (100 : Rat)) - 1 / (((4185 * 239 : Nat) : Rat))) = (8201783 : Rat) / (20004300 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 8201783 20004300 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((3253049207217 : Rat) / (6250000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((68915527 : Rat) / (50000000 : Rat)) = (35869696075566750252967 : Rat) / (50000000000000000000000 : Rat) := by grind only
    have heqR : ((589999 : Rat) / (1000000 : Rat)) * ((76722557 : Rat) / (100000000 : Rat)) = (45266231907443 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 35869696075566750252967 50000000000000000000000 239 45266231907443 100000000000000 100 (by decide) (by decide) (by decide))

def r3_s2_cert : KappaCert where
  p := ((41 : Rat) / (100 : Rat))
  mu := ((51 : Rat) / (100 : Rat))
  lam := ((1 : Rat) / (5 : Rat))
  wn := 57
  wd := 100
  km := 17544
  m0 := 1024
  p0 := 256
  eta0 := ((537 : Rat) / (1000 : Rat))
  s1 := ((1024537 : Rat) / (1024000 : Rat))
  s2 := ((1999271 : Rat) / (2000000 : Rat))
  s1_m1_lo := ((17097291521 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((8553128791 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((3443493257 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((430279763 : Rat) / (625000000 : Rat))
  N0_hi := ((221507927 : Rat) / (200000000 : Rat))
  C_c := ((2768300339 : Rat) / (2500000000 : Rat))
  C_s := ((40881 : Rat) / (100000000 : Rat))
  z_pow_lo := ((26540701138542131207764132279931111440496751073557618707 : Rat) / (10000000000 : Rat))
  n_pow_hi := ((23962958635235367165257016052625408403244691139095387279 : Rat) / (10000000000 : Rat))
  phi0_lo := ((11075718523 : Rat) / (10000000000 : Rat))
  r0 := ((23926247 : Rat) / (20000000 : Rat))
  c1 := ((64289237 : Rat) / (100000000 : Rat))
  k0 := ((32814699 : Rat) / (100000000 : Rat))
  val_u := ((4998040709 : Rat) / (5000000000 : Rat))
  one_plus_u := ((86817289 : Rat) / (50000000 : Rat))
  rho_mid := ((13388429 : Rat) / (20000000 : Rat))
  r_lam := ((1484833344297 : Rat) / (25000000000000 : Rat))
  p_star_short := ((409999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 537 1000 (by decide) (by decide), rat_div_pos_of_nat 1024537 1024000 (by decide) (by decide), rat_div_pos_of_nat 1999271 2000000 (by decide) (by decide), rat_div_pos_of_nat 17097291521 10000000000 (by decide) (by decide), rat_div_pos_of_nat 3443493257 5000000000 (by decide) (by decide), rat_div_pos_of_nat 221507927 200000000 (by decide) (by decide), rat_div_pos_of_nat 2768300339 2500000000 (by decide) (by decide), rat_div_pos_of_nat 40881 100000000 (by decide) (by decide), rat_div_pos_of_nat 11075718523 10000000000 (by decide) (by decide), rat_div_pos_of_nat 23926247 20000000 (by decide) (by decide), rat_div_pos_of_nat 64289237 100000000 (by decide) (by decide), rat_div_pos_of_nat 32814699 100000000 (by decide) (by decide), rat_div_pos_of_nat 4998040709 5000000000 (by decide) (by decide), rat_div_pos_of_nat 86817289 50000000 (by decide) (by decide), rat_div_pos_of_nat 13388429 20000000 (by decide) (by decide), rat_div_pos_of_nat 409999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 17097291521 10000000000 1024537 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024537 1024000 1024 8553128791 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 3443493257 5000000000 1999271 2000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 1999271 2000000 1024 430279763 625000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((2768300339 : Rat) / (2500000000 : Rat)) + ((40881 : Rat) / (100000000 : Rat)) * ((537 : Rat) / (1000 : Rat)) = (110753966657 : Rat) / (100000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 26540701138542131207764132279931111440496751073557618707 10000000000 110753966657 100000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 221507927 200000000 1023 23962958635235367165257016052625408403244691139095387279 10000000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 23926247 20000000 57 11075718523 10000000000 100 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 13388429 20000000 4998040709 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 1 5 100 1484833344297 25000000000000 57 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((41 : Rat) / (100 : Rat)) - 1 / (((17544 * 57 : Nat) : Rat))) = (14750143 : Rat) / (25000200 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 14750143 25000200 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((1484833344297 : Rat) / (25000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((86817289 : Rat) / (50000000 : Rat)) = (5156368222746852850609 : Rat) / (50000000000000000000000 : Rat) := by grind only
    have heqR : ((409999 : Rat) / (1000000 : Rat)) * ((13388429 : Rat) / (20000000 : Rat)) = (5489242501571 : Rat) / (20000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 5156368222746852850609 50000000000000000000000 57 5489242501571 20000000000000 100 (by decide) (by decide) (by decide))

def r3_s3_cert : KappaCert where
  p := ((1 : Rat) / (3 : Rat))
  mu := ((29 : Rat) / (50 : Rat))
  lam := ((9 : Rat) / (50 : Rat))
  wn := 29
  wd := 100
  km := 34483
  m0 := 1024
  p0 := 256
  eta0 := ((459 : Rat) / (1000 : Rat))
  s1 := ((1024459 : Rat) / (1024000 : Rat))
  s2 := ((4998879 : Rat) / (5000000 : Rat))
  s1_m1_lo := ((790809509 : Rat) / (500000000 : Rat))
  s1_m_hi := ((3164655933 : Rat) / (2000000000 : Rat))
  s2_m1_lo := ((3975122629 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((3974231407 : Rat) / (5000000000 : Rat))
  N0_hi := ((1057339389 : Rat) / (1000000000 : Rat))
  C_c := ((1321527379 : Rat) / (1250000000 : Rat))
  C_s := ((2560521 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((62456096502935686236636128051587607 : Rat) / (10000000000 : Rat))
  n_pow_hi := ((59066700693219619920599624608366079 : Rat) / (10000000000 : Rat))
  phi0_lo := ((10573824087 : Rat) / (10000000000 : Rat))
  r0 := ((15151933 : Rat) / (12500000 : Rat))
  c1 := ((27978479 : Rat) / (50000000 : Rat))
  k0 := ((15088707 : Rat) / (100000000 : Rat))
  val_u := ((4997946407 : Rat) / (5000000000 : Rat))
  one_plus_u := ((96058891 : Rat) / (50000000 : Rat))
  rho_mid := ((256489 : Rat) / (390625 : Rat))
  r_lam := ((135190143319 : Rat) / (50000000000000 : Rat))
  p_star_short := ((33333233 : Rat) / (100000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 459 1000 (by decide) (by decide), rat_div_pos_of_nat 1024459 1024000 (by decide) (by decide), rat_div_pos_of_nat 4998879 5000000 (by decide) (by decide), rat_div_pos_of_nat 790809509 500000000 (by decide) (by decide), rat_div_pos_of_nat 3975122629 5000000000 (by decide) (by decide), rat_div_pos_of_nat 1057339389 1000000000 (by decide) (by decide), rat_div_pos_of_nat 1321527379 1250000000 (by decide) (by decide), rat_div_pos_of_nat 2560521 10000000000 (by decide) (by decide), rat_div_pos_of_nat 10573824087 10000000000 (by decide) (by decide), rat_div_pos_of_nat 15151933 12500000 (by decide) (by decide), rat_div_pos_of_nat 27978479 50000000 (by decide) (by decide), rat_div_pos_of_nat 15088707 100000000 (by decide) (by decide), rat_div_pos_of_nat 4997946407 5000000000 (by decide) (by decide), rat_div_pos_of_nat 96058891 50000000 (by decide) (by decide), rat_div_pos_of_nat 256489 390625 (by decide) (by decide), rat_div_pos_of_nat 33333233 100000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 790809509 500000000 1024459 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024459 1024000 1024 3164655933 2000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 3975122629 5000000000 4998879 5000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 4998879 5000000 1024 3974231407 5000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((1321527379 : Rat) / (1250000000 : Rat)) + ((2560521 : Rat) / (10000000000 : Rat)) * ((459 : Rat) / (1000 : Rat)) = (10573394311139 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 62456096502935686236636128051587607 10000000000 10573394311139 10000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 1057339389 1000000000 1023 59066700693219619920599624608366079 10000000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 15151933 12500000 29 10573824087 10000000000 100 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 256489 390625 4997946407 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 9 50 100 135190143319 50000000000000 29 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((1 : Rat) / (3 : Rat)) - 1 / (((34483 * 29 : Nat) : Rat))) = (2000017 : Rat) / (3000021 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 2000017 3000021 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((135190143319 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((96058891 : Rat) / (50000000 : Rat)) = (259724304827180043471 : Rat) / (50000000000000000000000 : Rat) := by grind only
    have heqR : ((33333233 : Rat) / (100000000 : Rat)) * ((256489 : Rat) / (390625 : Rat)) = (8549607598937 : Rat) / (39062500000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 259724304827180043471 50000000000000000000000 29 8549607598937 39062500000000 100 (by decide) (by decide) (by decide))

def r4_s1_cert : KappaCert where
  p := ((59 : Rat) / (125 : Rat))
  mu := ((411 : Rat) / (1000 : Rat))
  lam := ((61 : Rat) / (500 : Rat))
  wn := 1011
  wd := 500
  km := 990
  m0 := 1024
  p0 := 256
  eta0 := ((79 : Rat) / (100 : Rat))
  s1 := ((102479 : Rat) / (102400 : Rat))
  s2 := ((9993103 : Rat) / (10000000 : Rat))
  s1_m1_lo := ((5502568401 : Rat) / (2500000000 : Rat))
  s1_m_hi := ((22027254187 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((2468551119 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((4933697119 : Rat) / (10000000000 : Rat))
  N0_hi := ((13001838977 : Rat) / (10000000000 : Rat))
  C_c := ((812226379 : Rat) / (625000000 : Rat))
  C_s := ((491853 : Rat) / (625000000 : Rat))
  z_pow_lo := ((1101366027342197520527022847927191167875866013069477610048178049700798475416502117908819426669103616489675303770342720019761401 : Rat) / (2000000000 : Rat))
  n_pow_hi := ((4235387707264198083022806385404876597340331944262106242412052485115161762390031377404762820910390394162083357386659903925538717 : Rat) / (10000000000 : Rat))
  phi0_lo := ((13001949211 : Rat) / (10000000000 : Rat))
  r0 := ((22772627 : Rat) / (20000000 : Rat))
  c1 := ((117757713 : Rat) / (100000000 : Rat))
  k0 := ((129477379 : Rat) / (100000000 : Rat))
  val_u := ((499779667 : Rat) / (500000000 : Rat))
  one_plus_u := ((156097459 : Rat) / (100000000 : Rat))
  rho_mid := ((31838669 : Rat) / (50000000 : Rat))
  r_lam := ((35330609612401 : Rat) / (100000000000000 : Rat))
  p_star_short := ((471999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 79 100 (by decide) (by decide), rat_div_pos_of_nat 102479 102400 (by decide) (by decide), rat_div_pos_of_nat 9993103 10000000 (by decide) (by decide), rat_div_pos_of_nat 5502568401 2500000000 (by decide) (by decide), rat_div_pos_of_nat 2468551119 5000000000 (by decide) (by decide), rat_div_pos_of_nat 13001838977 10000000000 (by decide) (by decide), rat_div_pos_of_nat 812226379 625000000 (by decide) (by decide), rat_div_pos_of_nat 491853 625000000 (by decide) (by decide), rat_div_pos_of_nat 13001949211 10000000000 (by decide) (by decide), rat_div_pos_of_nat 22772627 20000000 (by decide) (by decide), rat_div_pos_of_nat 117757713 100000000 (by decide) (by decide), rat_div_pos_of_nat 129477379 100000000 (by decide) (by decide), rat_div_pos_of_nat 499779667 500000000 (by decide) (by decide), rat_div_pos_of_nat 156097459 100000000 (by decide) (by decide), rat_div_pos_of_nat 31838669 50000000 (by decide) (by decide), rat_div_pos_of_nat 471999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 5502568401 2500000000 102479 102400 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 102479 102400 1024 22027254187 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2468551119 5000000000 9993103 10000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 9993103 10000000 1024 4933697119 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((812226379 : Rat) / (625000000 : Rat)) + ((491853 : Rat) / (625000000 : Rat)) * ((79 : Rat) / (100 : Rat)) = (81261494287 : Rat) / (62500000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 1101366027342197520527022847927191167875866013069477610048178049700798475416502117908819426669103616489675303770342720019761401 2000000000 81261494287 62500000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 13001838977 10000000000 1023 4235387707264198083022806385404876597340331944262106242412052485115161762390031377404762820910390394162083357386659903925538717 10000000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 22772627 20000000 1011 13001949211 10000000000 500 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 31838669 50000000 499779667 500000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 61 500 500 35330609612401 100000000000000 1011 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((59 : Rat) / (125 : Rat)) - 1 / (((990 * 1011 : Nat) : Rat))) = (13211773 : Rat) / (25022250 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 13211773 25022250 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((35330609612401 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((156097459 : Rat) / (100000000 : Rat)) = (55150183854167865988049 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((471999 : Rat) / (1000000 : Rat)) * ((31838669 : Rat) / (50000000 : Rat)) = (15027819929331 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 55150183854167865988049 100000000000000000000000 1011 15027819929331 50000000000000 500 (by decide) (by decide) (by decide))

def r4_s2_cert : KappaCert where
  p := ((167 : Rat) / (500 : Rat))
  mu := ((71 : Rat) / (125 : Rat))
  lam := ((33 : Rat) / (200 : Rat))
  wn := 191
  wd := 500
  km := 5236
  m0 := 1024
  p0 := 256
  eta0 := ((129 : Rat) / (250 : Rat))
  s1 := ((256129 : Rat) / (256000 : Rat))
  s2 := ((312421 : Rat) / (312500 : Rat))
  s1_m1_lo := ((334850319 : Rat) / (200000000 : Rat))
  s1_m_hi := ((1675095261 : Rat) / (1000000000 : Rat))
  s2_m1_lo := ((3860477259 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((7719002661 : Rat) / (10000000000 : Rat))
  N0_hi := ((10735664913 : Rat) / (10000000000 : Rat))
  C_c := ((2146829403 : Rat) / (2000000000 : Rat))
  C_s := ((294257 : Rat) / (1000000000 : Rat))
  z_pow_lo := ((185281371265965330313329206168284562489719 : Rat) / (5000000000 : Rat))
  n_pow_hi := ((345154398932162024779619468904855539273357 : Rat) / (10000000000 : Rat))
  phi0_lo := ((2684035801 : Rat) / (2500000000 : Rat))
  r0 := ((120435309 : Rat) / (100000000 : Rat))
  c1 := ((64188921 : Rat) / (100000000 : Rat))
  k0 := ((5078353 : Rat) / (25000000 : Rat))
  val_u := ((49977383 : Rat) / (50000000 : Rat))
  one_plus_u := ((5874001 : Rat) / (3125000 : Rat))
  rho_mid := ((15730081 : Rat) / (25000000 : Rat))
  r_lam := ((894395320613 : Rat) / (100000000000000 : Rat))
  p_star_short := ((333999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 129 250 (by decide) (by decide), rat_div_pos_of_nat 256129 256000 (by decide) (by decide), rat_div_pos_of_nat 312421 312500 (by decide) (by decide), rat_div_pos_of_nat 334850319 200000000 (by decide) (by decide), rat_div_pos_of_nat 3860477259 5000000000 (by decide) (by decide), rat_div_pos_of_nat 10735664913 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2146829403 2000000000 (by decide) (by decide), rat_div_pos_of_nat 294257 1000000000 (by decide) (by decide), rat_div_pos_of_nat 2684035801 2500000000 (by decide) (by decide), rat_div_pos_of_nat 120435309 100000000 (by decide) (by decide), rat_div_pos_of_nat 64188921 100000000 (by decide) (by decide), rat_div_pos_of_nat 5078353 25000000 (by decide) (by decide), rat_div_pos_of_nat 49977383 50000000 (by decide) (by decide), rat_div_pos_of_nat 5874001 3125000 (by decide) (by decide), rat_div_pos_of_nat 15730081 25000000 (by decide) (by decide), rat_div_pos_of_nat 333999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 334850319 200000000 256129 256000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 256129 256000 1024 1675095261 1000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 3860477259 5000000000 312421 312500 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 312421 312500 1024 7719002661 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((2146829403 : Rat) / (2000000000 : Rat)) + ((294257 : Rat) / (1000000000 : Rat)) * ((129 : Rat) / (250 : Rat)) = (8387238579 : Rat) / (7812500000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 185281371265965330313329206168284562489719 5000000000 8387238579 7812500000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 10735664913 10000000000 1023 345154398932162024779619468904855539273357 10000000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 120435309 100000000 191 2684035801 2500000000 500 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 15730081 25000000 49977383 50000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 33 200 500 894395320613 100000000000000 191 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((167 : Rat) / (500 : Rat)) - 1 / (((5236 * 191 : Nat) : Rat))) = (20814113 : Rat) / (31252375 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 20814113 31252375 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((894395320613 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((5874001 : Rat) / (3125000 : Rat)) = (52536790076766700131 : Rat) / (3125000000000000000000 : Rat) := by grind only
    have heqR : ((333999 : Rat) / (1000000 : Rat)) * ((15730081 : Rat) / (25000000 : Rat)) = (5253831323919 : Rat) / (25000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 52536790076766700131 3125000000000000000000 191 5253831323919 25000000000000 500 (by decide) (by decide) (by decide))

def r4_s3_cert : KappaCert where
  p := ((279 : Rat) / (1000 : Rat))
  mu := ((617 : Rat) / (1000 : Rat))
  lam := ((41 : Rat) / (250 : Rat))
  wn := 21
  wd := 125
  km := 47620
  m0 := 1024
  p0 := 256
  eta0 := ((401 : Rat) / (1000 : Rat))
  s1 := ((1024401 : Rat) / (1024000 : Rat))
  s2 := ((2499621 : Rat) / (2500000 : Rat))
  s1_m1_lo := ((3731538859 : Rat) / (2500000000 : Rat))
  s1_m_hi := ((14932000543 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((8563307761 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((2140502391 : Rat) / (2500000000 : Rat))
  N0_hi := ((5169615339 : Rat) / (5000000000 : Rat))
  C_c := ((10338535899 : Rat) / (10000000000 : Rat))
  C_s := ((1733621 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((1370849202934449602339187 : Rat) / (2000000000 : Rat))
  n_pow_hi := ((3314546625518917891642613 : Rat) / (5000000000 : Rat))
  phi0_lo := ((2067928469 : Rat) / (2000000000 : Rat))
  r0 := ((3812339 : Rat) / (3125000 : Rat))
  c1 := ((2474327 : Rat) / (5000000 : Rat))
  k0 := ((1651907 : Rat) / (20000000 : Rat))
  val_u := ((9996000703 : Rat) / (10000000000 : Rat))
  one_plus_u := ((40663987 : Rat) / (20000000 : Rat))
  rho_mid := ((66390917 : Rat) / (100000000 : Rat))
  r_lam := ((530142173 : Rat) / (25000000000000 : Rat))
  p_star_short := ((278999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 401 1000 (by decide) (by decide), rat_div_pos_of_nat 1024401 1024000 (by decide) (by decide), rat_div_pos_of_nat 2499621 2500000 (by decide) (by decide), rat_div_pos_of_nat 3731538859 2500000000 (by decide) (by decide), rat_div_pos_of_nat 8563307761 10000000000 (by decide) (by decide), rat_div_pos_of_nat 5169615339 5000000000 (by decide) (by decide), rat_div_pos_of_nat 10338535899 10000000000 (by decide) (by decide), rat_div_pos_of_nat 1733621 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2067928469 2000000000 (by decide) (by decide), rat_div_pos_of_nat 3812339 3125000 (by decide) (by decide), rat_div_pos_of_nat 2474327 5000000 (by decide) (by decide), rat_div_pos_of_nat 1651907 20000000 (by decide) (by decide), rat_div_pos_of_nat 9996000703 10000000000 (by decide) (by decide), rat_div_pos_of_nat 40663987 20000000 (by decide) (by decide), rat_div_pos_of_nat 66390917 100000000 (by decide) (by decide), rat_div_pos_of_nat 278999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3731538859 2500000000 1024401 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024401 1024000 1024 14932000543 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 8563307761 10000000000 2499621 2500000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 2499621 2500000 1024 2140502391 2500000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((10338535899 : Rat) / (10000000000 : Rat)) + ((1733621 : Rat) / (10000000000 : Rat)) * ((401 : Rat) / (1000 : Rat)) = (10339231081021 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 1370849202934449602339187 2000000000 10339231081021 10000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 5169615339 5000000000 1023 3314546625518917891642613 5000000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 3812339 3125000 21 2067928469 2000000000 125 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 66390917 100000000 9996000703 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 41 250 125 530142173 25000000000000 21 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((279 : Rat) / (1000 : Rat)) - 1 / (((47620 * 21 : Nat) : Rat))) = (36050771 : Rat) / (50001000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 36050771 50001000 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((530142173 : Rat) / (25000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((40663987 : Rat) / (20000000 : Rat)) = (862307777281614027 : Rat) / (20000000000000000000000 : Rat) := by grind only
    have heqR : ((278999 : Rat) / (1000000 : Rat)) * ((66390917 : Rat) / (100000000 : Rat)) = (18522999452083 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 862307777281614027 20000000000000000000000 21 18522999452083 100000000000000 125 (by decide) (by decide) (by decide))

def r4_s4_cert : KappaCert where
  p := ((1 : Rat) / (4 : Rat))
  mu := ((63 : Rat) / (100 : Rat))
  lam := ((163 : Rat) / (1000 : Rat))
  wn := 99
  wd := 1000
  km := 10102
  m0 := 1024
  p0 := 256
  eta0 := ((339 : Rat) / (1000 : Rat))
  s1 := ((1024339 : Rat) / (1024000 : Rat))
  s2 := ((624931 : Rat) / (625000 : Rat))
  s1_m1_lo := ((14030001369 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((14034646067 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((2232998491 : Rat) / (2500000000 : Rat))
  s2_m_hi := ((8931007873 : Rat) / (10000000000 : Rat))
  N0_hi := ((10206912319 : Rat) / (10000000000 : Rat))
  C_c := ((10206490717 : Rat) / (10000000000 : Rat))
  C_s := ((9957 : Rat) / (80000000 : Rat))
  z_pow_lo := ((12819274838677787487 : Rat) / (10000000000 : Rat))
  n_pow_hi := ((12558994672015595403 : Rat) / (10000000000 : Rat))
  phi0_lo := ((10207244999 : Rat) / (10000000000 : Rat))
  r0 := ((2460449 : Rat) / (2000000 : Rat))
  c1 := ((10150497 : Rat) / (25000000 : Rat))
  k0 := ((1195757 : Rat) / (25000000 : Rat))
  val_u := ((9996534331 : Rat) / (10000000000 : Rat))
  one_plus_u := ((206910121 : Rat) / (100000000 : Rat))
  rho_mid := ((70121129 : Rat) / (100000000 : Rat))
  r_lam := ((1102301 : Rat) / (100000000000000 : Rat))
  p_star_short := ((249999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 339 1000 (by decide) (by decide), rat_div_pos_of_nat 1024339 1024000 (by decide) (by decide), rat_div_pos_of_nat 624931 625000 (by decide) (by decide), rat_div_pos_of_nat 14030001369 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2232998491 2500000000 (by decide) (by decide), rat_div_pos_of_nat 10206912319 10000000000 (by decide) (by decide), rat_div_pos_of_nat 10206490717 10000000000 (by decide) (by decide), rat_div_pos_of_nat 9957 80000000 (by decide) (by decide), rat_div_pos_of_nat 10207244999 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2460449 2000000 (by decide) (by decide), rat_div_pos_of_nat 10150497 25000000 (by decide) (by decide), rat_div_pos_of_nat 1195757 25000000 (by decide) (by decide), rat_div_pos_of_nat 9996534331 10000000000 (by decide) (by decide), rat_div_pos_of_nat 206910121 100000000 (by decide) (by decide), rat_div_pos_of_nat 70121129 100000000 (by decide) (by decide), rat_div_pos_of_nat 249999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 14030001369 10000000000 1024339 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024339 1024000 1024 14034646067 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2232998491 2500000000 624931 625000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 624931 625000 1024 8931007873 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((10206490717 : Rat) / (10000000000 : Rat)) + ((9957 : Rat) / (80000000 : Rat)) * ((339 : Rat) / (1000 : Rat)) = (81655301159 : Rat) / (80000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 12819274838677787487 10000000000 81655301159 80000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 10206912319 10000000000 1023 12558994672015595403 10000000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 2460449 2000000 99 10207244999 10000000000 1000 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 70121129 100000000 9996534331 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 163 1000 1000 1102301 100000000000000 99 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((1 : Rat) / (4 : Rat)) - 1 / (((10102 * 99 : Nat) : Rat))) = (1500149 : Rat) / (2000196 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 1500149 2000196 256 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((1102301 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((206910121 : Rat) / (100000000 : Rat)) = (2280772539794331 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((249999 : Rat) / (1000000 : Rat)) * ((70121129 : Rat) / (100000000 : Rat)) = (17530212128871 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 2280772539794331 100000000000000000000000 99 17530212128871 100000000000000 1000 (by decide) (by decide) (by decide))

end KimLiuRamsey
