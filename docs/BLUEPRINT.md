# Formal Blueprint & Claim-to-Artifact Map (`kim-liu-ramsey-lean4`)

This blueprint maps every formalized theorem, corollary, lemma, and Section 8 extension in `kim-liu-ramsey-lean4` to its exact Lean 4 declaration, rational certificate entry, standalone verifier check, and verification tier.

## 1. Module Dependency Graph (`Init`-Only Lean `4.35.0`)

```mermaid
flowchart TD
  CR["ConvexRat.lean (1,365 lines)<br/>Rational AM-GM, Holder, Bernoulli, Chord Convexity"]
  KW["KappaWitness.lean (1,349 lines)<br/>KappaCert Soundness & 10 Baseline Certificates"]
  GR["GraphRamsey.lean (1,519 lines)<br/>SimpleGraph, EdgeColoring, Cut (Lem. 4.2), Erdos-Szekeres"]
  WP["WeightedPotential.lean (2,791 lines)<br/>Potential Phi_p*, Quantitative Sinkhorn, Claim 5.1"]
  TC["TwoColorBounds.lean (1,066 lines)<br/>Thm. 3.2, Cor. 4.3, Cor. 4.5 (3.628^k), Lem. 4.6-4.7, Thm. 1.1 (3.546^k)"]
  MC["MulticolorBounds.lean (2,307 lines)<br/>Thm. 6.1, Def. 6.2, Thm. 6.3, Thm. 1.2 (24.24^k & 249.23^k)"]
  DC["DescentCerts.lean (2,739 lines)<br/>40 Kernel-Decided KappaCerts (Sharpened & Section 8)"]
  WD["WeightedDescent.lean (5,433 lines)<br/>Retained-Set Cut, R(k,k) <= 3.499^k, R_3 <= 24.13^k, R_4 <= 248.50^k"]
  SB["SharpnessAndBarriers.lean (3,809 lines)<br/>Claim 5.1 Sharpness, Thm. 6.3 r^r Comparison, Lu-Wang Hyperbola & Circle"]
  ROOT["KimLiuRamsey.lean + CheckAxioms.lean + audit_lean_axioms.py"]

  CR --> KW
  CR --> GR
  KW --> WP
  GR --> WP
  WP --> TC
  TC --> MC
  KW --> DC
  MC --> WD
  DC --> WD
  WD --> SB
  SB --> ROOT
```

## 2. Claim-to-Artifact Ledger

| Mathematical Claim | Exact Formal Statement / Convention | Lean 4 Declaration & File | Companion Certificate / Verifier | Provenance Tier |
| :--- | :--- | :--- | :--- | :--- |
| **Kim–Liu Cor. 4.5** | $\exists K_0 \ge 1, \forall k \ge K_0, 250^k N \ge 907^k \implies R(k,k) \le N$ ($3.628^k$) | `KimLiuRamsey.kim_liu_corollary_4_5_ramsey_3_628` (`TwoColorBounds.lean`) | `CERT_KIM_LIU_2026.json` · `verify_all_kim_liu.py` | **Tier 1** (Pure Lean Kernel) + **Tier 3** |
| **Kim–Liu Lem. 4.7** | $(2/7, 3/4)$ and $(3/4, 2/7)$ are globally admissible | `KimLiuRamsey.lemma_4_7_admissible_2_7_and_3_4` (`TwoColorBounds.lean`) | `CERT_KIM_LIU_2026.json` · `verify_all_kim_liu.py` | **Tier 1** + **Tier 3** |
| **Kim–Liu Thm. 1.1** | $\exists K_0 \ge 1, \forall k \ge K_0, 500^k N \ge 1773^k \implies R(k,k) \le N$ ($3.546^k$) | `KimLiuRamsey.kim_liu_theorem_1_1_ramsey_3_546` (`TwoColorBounds.lean`) | `CERT_KIM_LIU_2026.json` · `verify_all_kim_liu.py` | **Tier 1** + **Tier 3** |
| **Kim–Liu Thm. 1.2** | $R_3(k) \le 24.24^k$ (`100^k N >= 2424^k`) and $R_4(k) \le 249.23^k$ (`100^k N >= 24923^k`) | `KimLiuRamsey.kim_liu_theorem_1_2` (`MulticolorBounds.lean`) | `CERT_KIM_LIU_2026.json` · `verify_all_kim_liu.py` | **Tier 1** + **Tier 3** |
| **Sec. 8 Blue Descent** | $\exists K_0 \ge 1, \forall k \ge K_0, 1000^k N \ge 3499^k \implies R(k,k) \le N$ ($3.499^k < 3.5^k$) | `KimLiuRamsey.kim_liu_section_8_ramsey_3_499` (`WeightedDescent.lean`) | `CERT_KIM_LIU_2026.json` (19 `K_st=25` cones) | **Tier 1** + **Tier 3** |
| **Sharpened $R_3(k), R_4(k)$** | $R_3(k) \le 24.13^k$ (`B' = 24129/1000`) and $R_4(k) \le 248.50^k$ (`B' = 49699/200`) | `KimLiuRamsey.improved_three_colors_24_13`, `improved_four_colors_248_50` (`WeightedDescent.lean`) | `CERT_KIM_LIU_2026.json` (`DescentCerts.lean`) | **Tier 1** + **Tier 3** |
| **Claim 5.1 Row Re-Opt (Line 988)** | Negative worst-case resolution: uniform row weights are exact maximizers on all 2-block row-regular graphs, constructively realized by `circulantTwoBlockGraph` | `row_reoptimization_exact_invariance`, `exists_sharp_two_block_graph` (`SharpnessAndBarriers.lean`) | Kernel-only (`[propext, Quot.sound]`) | **Tier 1** |
| **Lu–Wang Lower Barriers (Line 984)** | Level I (`WeightedBookDeriv`): $(2-\sigma)(2-\tau) \ge 2 \implies B_{\mathrm{pair}} > 2.914, B_{\mathrm{cor43}} > 2.80$; Level II (`MultiStageDescentDeriv`): $\sigma^2 + \tau^2 \le 1 \implies B_{\mathrm{pair}} \ge 2, B_{\mathrm{cor43}} > 2.30$ | `weighted_book_hyperbola_lower_barrier`, `multi_stage_descent_circle_lower_barrier` (`SharpnessAndBarriers.lean`) | Kernel + `verify_all_kim_liu.py` barrier check | **Tier 1** + **Tier 3** |
| **Thm. 6.3 $r^r$ Comparison (Line 986)** | Conditional final-step barrier ($B_{r-1} \ge r^{r-1} \implies B_r > r^r$), small-weight $\Theta(\sqrt{w})$ loss, and vanishing-weight upper bound $\inf B_r \le r^r$ ($\forall r \ge 2$, $B_5 \le 3125(1+\varepsilon)^5$); global non-existence of finite-weight $B_5 < 3125$ remains open | `theorem_6_3_final_step_r_pow_r_barrier`, `kappa_small_weight_sqrt_loss`, `theorem_6_3_iterated_infimum_le_r_pow_r`, `theorem_6_3_r5_approaches_3125` (`SharpnessAndBarriers.lean`) | Kernel-only | **Tier 1** |

## 3. Definitional Scope Notes

- **Relational Exponential Convention:** All asymptotic Ramsey theorems quantify over finite loopless symmetric graphs `SimpleGraph N` (or symmetric `EdgeColoring r N`) on `Fin N` with `den^k * N >= num^k` (meaning $N \ge \lceil B^k \rceil$). Because every underlying `KappaCert` establishes a strictly smaller rational raw base $B_{\mathrm{raw}} < B$, $R_r(k) \le \lfloor B^k \rfloor \le B^k$ holds for all sufficiently large $k \ge K_0$.
- **Inductive Derivation Scope in `SharpnessAndBarriers.lean`:** `WeightedBookDeriv` and `MultiStageDescentDeriv` formalize arbitrary finite trees of Erdős–Szekeres, symmetry, monotonicity, cone interpolation, and Lemma 4.6 degree-threshold weighted-book / $K$-stage retained-set descents (`p <= 1 - tau` / `p_e <= 1 - tau`) with iterated off-diagonal page reuse.
- **Companion Further Improvements:** For multicolor bounds strictly pushing past single-book weighted induction via Simultaneous Subset-Overlap Theory ($R_3(k) \le 23.0204^k$, $R_4(k) \le 236.3960^k$, $R_5(k) \le 3088.1200^k < 3125^k$), see [`ysmouhib/multicolor-overlap-ramsey-bounds`](https://github.com/ysmouhib/multicolor-overlap-ramsey-bounds).
