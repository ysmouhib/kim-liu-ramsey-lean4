# Complete Pure-Kernel Lean 4 Formalization & Section 8 Extensions of Kim & Liu (`arXiv:2612.22375`)

[![CI](https://github.com/ysmouhib/kim-liu-ramsey-lean4/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ysmouhib/kim-liu-ramsey-lean4/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean/lean-toolchain)
[![Verifier](https://img.shields.io/badge/verifier-Python%203.11%2B%20stdlib%20zero--float-brightgreen.svg)](verify_all.py)
[![Manifest](https://img.shields.io/badge/manifest-18%20SHA--256%20files-007ec6.svg)](manifest.json)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25538915-007ec6.svg)](https://doi.org/10.5281/zenodo.25538915)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Author:** Younes Mouhib (Independent Researcher · `ysmouhib@gmail.com`)  
**Formalized Preprint:** Jaehoon Kim & Hong Liu, *"Reading books with weights improves Ramsey upper bounds"*, [`arXiv:2612.22375`](https://arxiv.org/abs/2612.22375) (Dec 14, 2026)  
**Companion Extension Repo:** [`ysmouhib/multicolor-overlap-ramsey-bounds`](https://github.com/ysmouhib/multicolor-overlap-ramsey-bounds) ([`10.5281/zenodo.25538926`](https://doi.org/10.5281/zenodo.25538926); simultaneous multicolor overlaps pushing $R_3(k) \le 23.0204^k$, $R_4(k) \le 236.3960^k$, $R_5(k) \le 3088.1200^k < 3125^k$)

Self-contained, **pure-kernel (`Init`-only) Lean `4.35.0`** formalization of every theorem, corollary, lemma, and claim in Kim & Liu (`arXiv:2612.22375`), together with end-to-end kernel proofs of the unproved Section 8 retained-set weighted blue descent ($R(k,k) \le 3.499^k$), sharpened multicolor Theorem 1.2 chains ($R_3(k) \le 24.13^k$, $R_4(k) \le 248.50^k$), and formal theorems addressing all three Section 8 theoretical questions (`SharpnessAndBarriers.lean`).

![Kim-Liu Lean 4 Architecture](illustrations/00_overview.svg)

---

## At-a-Glance Headline Results

| Result | Certified Bound / Theorem | Kim & Liu (`arXiv:2612.22375`) | Verification Tier | Lean 4 Declaration |
| :--- | :--- | :--- | :--- | :--- |
| **Two-Color Diagonal $R(k, k)$** | $R(k, k) \le 3.628^k$ (`250^k N >= 907^k`) | Corollary 4.5 | **Tier 1** (`Init`-only Lean) + **Tier 3** | `kim_liu_corollary_4_5_ramsey_3_628` |
| **Two-Color Diagonal $R(k, k)$** | $R(k, k) \le 3.546^k$ (`500^k N >= 1773^k`) | Theorem 1.1 | **Tier 1** + **Tier 3** | `kim_liu_theorem_1_1_ramsey_3_546` |
| **Sec. 8 Blue Descent $R(k, k)$** | **$R(k, k) \le 3.499^k < 3.5^k$** (`1000^k N >= 3499^k`) | Sketched unproved (lines 978–980) | **Tier 1** + **Tier 3** | `kim_liu_section_8_ramsey_3_499` |
| **3-Color Diagonal $R_3(k)$** | $R_3(k) \le 24.24^k \to$ **$24.13^k$** (`B' = 24129/1000`) | Theorem 1.2 (`24.24^k`) | **Tier 1** + **Tier 3** | `kim_liu_theorem_1_2`, `improved_three_colors_24_13` |
| **4-Color Diagonal $R_4(k)$** | $R_4(k) \le 249.23^k \to$ **$248.50^k$** (`B' = 49699/200`) | Theorem 1.2 (`249.23^k`) | **Tier 1** + **Tier 3** | `kim_liu_theorem_1_2`, `improved_four_colors_248_50` |
| **Claim 5.1 Row Re-Opt (Line 988)** | **Negative (worst-case sharp):** uniform row weights maximize $\Xi$ on all 2-block row-regular graphs (`circulantTwoBlockGraph`) | Open Question (line 988) | **Tier 1** (`[propext, Quot.sound]`) | `row_reoptimization_exact_invariance`, `exists_sharp_two_block_graph` |
| **Lu–Wang Barriers (Line 984)** | **Affirmative (2 levels):** $(2-\sigma)(2-\tau) \ge 2$ ($B_{\mathrm{cor43}} > 2.80$) & $K$-stage $\sigma^2 + \tau^2 \le 1$ ($B_{\mathrm{cor43}} > 2.30$) | Open Question (line 984) | **Tier 1** + **Tier 3** | `weighted_book_hyperbola_lower_barrier`, `multi_stage_descent_circle_lower_barrier` |
| **Thm. 6.3 $r^r$ Behavior (Line 986)** | $\inf B_r \le r^r$ ($\forall r \ge 2$, $B_5 \le 3125(1+\varepsilon)^5$), $\Theta(\sqrt{w})$ drop, conditional $B_{r-1} \ge r^{r-1} \implies B_r > r^r$ | Open Question (line 986) | **Tier 1** | `theorem_6_3_iterated_infimum_le_r_pow_r`, `theorem_6_3_final_step_r_pow_r_barrier` |

> [!NOTE]
> **Notation & Scope Box:**
> - **Graph Quantification & Rational Base Convention:** Every asymptotic Ramsey bound quantifies over **all** finite loopless symmetric graphs `SimpleGraph N` (or symmetric `EdgeColoring r N`) on `Fin N`, proving existence of an injective monochromatic $k$-clique `Fin k → Fin N` for all $k \ge K_0$ whenever `den^k * N >= num^k` (i.e., $N \ge \lceil B^k \rceil$ with $B = \text{num}/\text{den}$). Because every certified `KappaCert` establishes a strictly smaller rational raw base $B_{\mathrm{raw}} < B$ (e.g., $24129/1000 < 24.13$, $49699/200 < 248.50$), $R_r(k) \le \lfloor B^k \rfloor \le B^k$ holds for all sufficiently large $k \ge K_0$.
> - **Exact Status of Section 8 Open Questions:** Claim 5.1 worst-case row re-optimization (line 988) is completely resolved in the negative; Lu–Wang universal lower barriers (line 984) are proved for arbitrary trees of Erdős–Szekeres, symmetry, monotonicity, cone interpolation, and Lemma 4.6 degree-threshold weighted books (`WeightedBookDeriv`) or arbitrary $K$-stage retained-set blue/red descents (`MultiStageDescentDeriv`); for Theorem 6.3 (line 986), we prove the sharp upper comparison $\inf B_r \le r^r$ ($\forall r \ge 2$), the small-weight $\Theta(\sqrt{w})$ instability drop, and the conditional final-step barrier $B_{r-1} \ge r^{r-1} \implies B_r > r^r$, while unconditional global non-existence of finite-weight $B_5 < 3125$ remains open.

---

## 60-Second Quickstart

```bash
git clone --depth 1 https://github.com/ysmouhib/kim-liu-ramsey-lean4.git
cd kim-liu-ramsey-lean4

# 1. Zero-dependency Python stdlib audit (manifest SHA-256 + 50/50 Lean parity + 60/60 tamper tests, ~2s)
python3 verify_all.py

# 2. Positive & 1-byte tamper-rejection unit tests
python3 -m unittest discover -s tests -v

# 3. Full Pure-Kernel Lean 4.35.0 build & dynamic Lean.collectAxioms audit (~3 min, zero Mathlib)
python3 lean/audit_lean_axioms.py
```

---

## 5-Tier Verification Architecture

| Tier | Standard | Role in This Repository |
| :--- | :--- | :--- |
| **Tier 1** | **Pure Lean `4.35.0` Kernel (`Init`-only)** | **All 9 modules (`22,443` lines, `425` source theorems, `1,119` `.thmInfo` declarations):** dynamically audited via `Lean.collectAxioms` (`48` `[]`, `1,071` standard `⊆ {propext, Classical.choice, Quot.sound}`, `0 sorryAx`, `0 native_decide`, `0` custom axioms). Every graph-level bound and analytic Sinkhorn/cut step is proved constructively over `Rat`. |
| **Tier 2** | Lean `native_decide` | **Unused (`0` declarations).** All 50 `KappaCert` witnesses are kernel-checked via `by decide`. |
| **Tier 3** | **Zero-Float Exact Python `Fraction`** | `verify_all_kim_liu.py` + `CERT_KIM_LIU_2026.json` independently re-verify all 50 `KappaCert` obligations, verbatim Lean source parity, proof chains, SHA-256 `manifest.json`, and 60 live tamper rejections. |
| **Tier 4 / 5** | Solver-Assisted / Float-Only | **None (`0` float tokens, `0` external solvers).** |

See [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md) for the complete dependency graph and claim-to-artifact ledger.

---

<details>
<summary><strong>Lean 4.35.0 Module Index (9 Init-Only Modules · 22,443 Lines · 425 Source Theorems · 1,119 .thmInfo Decls)</strong></summary>

| Module (`lean/KimLiuRamsey/`) | Lines | Role & Key Declarations |
| :--- | ---: | :--- |
| `ConvexRat.lean` | 1,365 | Rational Bernoulli, quadratic Bernoulli, $n$-variable AM-GM, integer-exponent Hölder, power tangents, chord convexity |
| `KappaWitness.lean` | 1,349 | Polynomial surrogate $f_M(x) = (1 + x/M)_+^M$, `kappaCert_refutes_both_fail`, 10 baseline `by decide` certificates |
| `GraphRamsey.lean` | 1,519 | `SimpleGraph`, `EdgeColoring`, balanced bipartite cut (`lemma_4_2_balanced_cut`), multicolor Erdős–Szekeres |
| `WeightedPotential.lean` | 2,791 | Weighted-book potential $\Phi_{p^*}$, quantitative Sinkhorn ascent (`sinkhorn_stationary_exists`), Claim 5.1 (`claim_5_1_pivot_dichotomy`) |
| `TwoColorBounds.lean` | 1,066 | Theorem 3.2, Corollary 4.3, Corollary 4.5 ($3.628^k$), Lemma 4.6, Lemma 4.7, Theorem 1.1 ($3.546^k$) |
| `MulticolorBounds.lean` | 2,307 | Theorem 6.1, `LevelAdmissible`, Theorem 6.3 (`theorem_6_3_level_step`), Theorem 1.2 ($24.24^k$ & $249.23^k$) |
| `DescentCerts.lean` | 2,739 | 40 kernel-decided (`by decide`) `KappaCert` rational witnesses for sharpened multicolor bounds and Section 8 descent |
| `WeightedDescent.lean` | 5,433 | `retained_set_cut_exists`, `lemma_4_6_max_deg_admissible`, `blue_descent_one_stage`, `improved_three_colors_24_13`, `improved_four_colors_248_50`, `kim_liu_section_8_ramsey_3_499` |
| `SharpnessAndBarriers.lean` | 3,809 | `row_reoptimization_exact_invariance`, `exists_sharp_two_block_graph`, `theorem_6_3_final_step_r_pow_r_barrier`, `kappa_small_weight_sqrt_loss`, `theorem_6_3_iterated_infimum_le_r_pow_r`, `weighted_book_hyperbola_lower_barrier`, `multi_stage_descent_circle_lower_barrier` |

</details>

---

## Literature Attribution & License

- **Formalized Source Paper:** Jaehoon Kim and Hong Liu, *"Reading books with weights improves Ramsey upper bounds"*, [`arXiv:2612.22375`](https://arxiv.org/abs/2612.22375) (Dec 2026).
- **License & Citation:** Released under the [MIT License](LICENSE). Zenodo Concept DOI: [`10.5281/zenodo.25538915`](https://doi.org/10.5281/zenodo.25538915) (`v1.0.0` DOI: [`10.5281/zenodo.25538916`](https://doi.org/10.5281/zenodo.25538916)). Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json).
