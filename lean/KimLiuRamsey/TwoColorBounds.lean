import KimLiuRamsey.WeightedPotential

/-!
# KimLiuRamsey.TwoColorBounds

Pure-kernel (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms)
formalization of Sections 3 and 4 and Theorem 1.1 of Jaehoon Kim and Hong Liu,
*"Reading books with weights improves Ramsey upper bounds"* (`arXiv:2612.22375`, Dec 14, 2026):

- **Theorem 3.2 (`theorem_3_2_weighted_induction`):** The weighted-book induction from one-step
  pivot dichotomy (`claim_5_1_pivot_dichotomy`) and uniform initial potential (`uniform_potential_lower`).
- **Definition 4.1 (`AdmissiblePair`)**, symmetry (`admissible_symm`), and Erdős–Szekeres
  admissibility (`admissible_erdos_szekeres`).
- **Corollary 4.3 (`corollary_4_3_pair_bound`)** and diagonal bound (`diagonal_bound_of_cert`).
- **Corollary 4.5 (`kim_liu_corollary_4_5_ramsey_3_628`):** $R(k, k) \le 3.628^k$ for all $k \ge K_0$.
- **Lemma 4.6 (`lemma_4_6_degree_admissible`)** and **Lemma 4.7 (`lemma_4_7_admissible_2_7_and_3_4`):**
  off-diagonal admissibility of $(3/4, 2/7)$ and $(2/7, 3/4)$.
- **Theorem 1.1 (`kim_liu_theorem_1_1_ramsey_3_546`):** $R(k, k) \le 3.546^k$ for all $k \ge K_0$.
-/

namespace KimLiuRamsey

set_option exponentiation.threshold 8192

/-! ## Section 1: Graph Complement, Degree Averaging, and Constant Absorption -/

theorem hasClique_compl_compl {N k : Nat} {G : SimpleGraph N}
    (h : HasClique G.compl.compl k) : HasClique G k := by
  obtain ⟨f, hmem, hinj, hadj⟩ := h
  refine ⟨f, hmem, hinj, ?_⟩
  intro i j hij
  have h1 := hadj i j hij
  have hne : f i ≠ f j := fun heq => hij (hinj i j heq)
  dsimp only [SimpleGraph.compl] at h1
  simp [hne] at h1
  exact h1

theorem orderedRedEdges_add_compl {N : Nat} (G : SimpleGraph N) :
    orderedRedEdges G + orderedRedEdges G.compl = N * (N - 1) := by
  unfold orderedRedEdges
  rw [← sumFinNat_add]
  have hrow : ∀ u : Fin N,
      sumFinNat N (fun v => if G.adj u v then 1 else 0) +
      sumFinNat N (fun v => if G.compl.adj u v then 1 else 0) = N - 1 := by
    intro u
    rw [← sumFinNat_add]
    have h1 : (fun v : Fin N =>
        (if G.adj u v then 1 else 0) + (if G.compl.adj u v then 1 else 0)) =
        (fun v : Fin N => if v = u then 0 else 1) := by
      funext v
      by_cases hvu : v = u
      · subst hvu
        dsimp only [SimpleGraph.compl]
        simp [G.loopless v]
      · have huv : u ≠ v := fun h => hvu h.symm
        have hcompl : G.compl.adj u v = !G.adj u v := by
          unfold SimpleGraph.compl; simp [huv]
        rw [hcompl]
        cases G.adj u v <;> simp [hvu]
    rw [h1]
    have htot : sumFinNat N (fun v : Fin N => (if v = u then 0 else 1) + (if v = u then 1 else 0)) = N := by
      have hconst : (fun v : Fin N => (if v = u then 0 else 1) + (if v = u then 1 else 0)) = fun _ => 1 := by
        funext v; by_cases h : v = u <;> simp [h]
      rw [hconst, sumFinNat_const, Nat.mul_one]
    rw [sumFinNat_add, sumFinNat_single] at htot
    omega
  rw [sumFinNat_congr hrow, sumFinNat_const]

theorem graphRedDensity_add_compl {N : Nat} (hN : 2 ≤ N) (G : SimpleGraph N) :
    graphRedDensity G + graphRedDensity G.compl = 1 := by
  unfold graphRedDensity
  have hden_nat : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
  have hden_pos : (0 : Rat) < ((N * (N - 1) : Nat) : Rat) := by exact_mod_cast hden_nat
  have hden_ne : ((N * (N - 1) : Nat) : Rat) ≠ 0 := by grind only
  have hsum_nat := orderedRedEdges_add_compl G
  have hsum_rat : ((orderedRedEdges G : Nat) : Rat) + ((orderedRedEdges G.compl : Nat) : Rat) =
      ((N * (N - 1) : Nat) : Rat) := by exact_mod_cast hsum_nat
  grind only

theorem exists_vertex_redDeg_ge {N : Nat} (hN : 2 ≤ N) (G : SimpleGraph N) {σ : Rat}
    (hdens : σ ≤ graphRedDensity G) :
    ∃ v : Fin N, σ * (((N - 1 : Nat) : Rat)) ≤ ((maskCard (fun u => G.adj v u) : Nat) : Rat) := by
  have hden_nat : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
  have hden_pos : (0 : Rat) < ((N * (N - 1) : Nat) : Rat) := by exact_mod_cast hden_nat
  unfold graphRedDensity at hdens
  have hmul := (rat_le_div_iff hden_pos).mp hdens
  have hcast_den : ((N * (N - 1) : Nat) : Rat) = (N : Rat) * (((N - 1 : Nat) : Rat)) := by
    exact_mod_cast rfl
  rw [hcast_den] at hmul
  have hsum_deg : ((orderedRedEdges G : Nat) : Rat) =
      sumFinRat N (fun v => ((maskCard (fun u => G.adj v u) : Nat) : Rat)) := by
    unfold orderedRedEdges maskCard
    rw [sumFinNat_toRat]
  rw [hsum_deg] at hmul
  exact Classical.byContradiction fun hno => by
    have hall : ∀ v : Fin N,
        ((maskCard (fun u => G.adj v u) : Nat) : Rat) - σ * (((N - 1 : Nat) : Rat)) < 0 := by
      intro v
      exact Classical.byContradiction fun hge => hno ⟨v, by grind only⟩
    have hPos : ∀ v : Fin N,
        0 < σ * (((N - 1 : Nat) : Rat)) - ((maskCard (fun u => G.adj v u) : Nat) : Rat) := by
      intro v; have := hall v; grind only
    have hv0 : Fin N := ⟨0, by omega⟩
    have hsum_pos : 0 < sumFinRat N (fun v =>
        σ * (((N - 1 : Nat) : Rat)) - ((maskCard (fun u => G.adj v u) : Nat) : Rat)) := by
      have hsingle : sumFinRat N (fun v =>
          if v = hv0 then σ * (((N - 1 : Nat) : Rat)) - ((maskCard (fun u => G.adj hv0 u) : Nat) : Rat)
          else 0) ≤
          sumFinRat N (fun v =>
            σ * (((N - 1 : Nat) : Rat)) - ((maskCard (fun u => G.adj v u) : Nat) : Rat)) := by
        apply sumFinRat_le; intro v
        by_cases hv : v = hv0
        · subst hv; simp only [↓reduceIte]; exact Rat.le_refl
        · simp only [hv, ↓reduceIte]
          have := hPos v
          grind only
      rw [sumFinRat_single] at hsingle
      have := hPos hv0
      grind only
    rw [sumFinRat_sub, sumFinRat_const] at hsum_pos
    grind only

/-- Constructive Bernoulli absorption of any multiplicative constant `C ≥ 1` into any strict
    exponential base gap `0 < B_raw < B_target`. -/
theorem absorb_const_base {C B_raw B_target : Rat}
    (_hC : 1 ≤ C) (hBraw : 0 < B_raw) (hlt : B_raw < B_target) :
    ∃ K0 : Nat, 1 ≤ K0 ∧ ∀ k : Nat, K0 ≤ k → C * B_raw ^ k ≤ B_target ^ k := by
  let δ := (B_target - B_raw) / B_raw
  have hδ_pos : 0 < δ := rat_div_pos (by grind only) hBraw
  have hBraw_ne : B_raw ≠ 0 := by grind only
  have h1pδ : 1 + δ = B_target / B_raw := by
    dsimp only [δ]; grind only
  obtain ⟨K_raw, hK_gt⟩ := rat_exists_nat_gt ((C - 1) / δ)
  refine ⟨K_raw + 1, by omega, ?_⟩
  intro k hk
  have hk_rat : (K_raw : Rat) ≤ (k : Rat) := by exact_mod_cast (by omega : K_raw ≤ k)
  have hdiv_le : (C - 1) / δ ≤ (k : Rat) := by grind only
  have hC_le : C ≤ 1 + (k : Rat) * δ := by
    have hm := (rat_div_le_iff hδ_pos).mp hdiv_le
    grind only
  have h1pδ_nn : 0 ≤ 1 + δ := by grind only
  have hbern := bernoulli_rat h1pδ_nn k
  rw [h1pδ, rat_div_pow B_target B_raw hBraw_ne k] at hbern
  have hC_div : C ≤ B_target ^ k / B_raw ^ k := Rat.le_trans hC_le hbern
  exact (rat_le_div_iff (rat_pow_pos hBraw k)).mp hC_div

/-! ## Section 2: Theorem 3.2 (`theorem_3_2_weighted_induction`, Kim–Liu Section 3 & Section 5.1) -/

theorem rat_div_cancel_left_factor {A B C : Rat} (hA : A ≠ 0) :
    A * (C / (A * B)) = C / B := by
  grind only

theorem rat_div_cancel_right_factor {A B C : Rat} (hB : B ≠ 0) :
    B * (C / (A * B)) = C / A := by
  grind only

/-- Inductive engine of Theorem 3.2: iterates `claim_5_1_pivot_dichotomy` until either `k_rem = 0`,
    `t_rem = 0`, or `target < |Y'|^c.d1` (where `(W1)` completes the red clique inside `Y'`). -/
theorem weighted_induction_loop {N : Nat} (c : KappaCert) (G : SimpleGraph N)
    {Y : Fin N → Bool} {C : Rat} (hC_pos : 0 < C)
    {k : Nat}
    (hW1 : ∀ (i : Nat) (Y' : Fin N → Bool), 1 ≤ i → i ≤ k → SubMask Y' Y →
      C ≤ ((maskCard Y' : Nat) : Rat) * c.lam ^ i → HasCliqueIn G Y' i) :
    ∀ (fuel : Nat) {X' Y' : Fin N → Bool} {k_rem t_rem : Nat},
      maskCard X' ≤ fuel →
      DisjointMask X' Y' →
      SubMask Y' Y →
      k_rem ≤ k →
      HasPotentialAtLeast G c.p_star c.d1 c.d2 X' Y'
        (C ^ c.d1 / ((c.lam ^ c.d1) ^ k_rem * (c.mu ^ c.d2) ^ t_rem)) →
      HasCliqueIn G (fun u => X' u || Y' u) k_rem ∨ HasCliqueIn G.compl X' t_rem
  | fuel, X', Y', 0, _, _, _, _, _, _ =>
      Or.inl (hasCliqueIn_zero G _)
  | fuel, X', Y', _ + 1, 0, _, _, _, _, _ =>
      Or.inr (hasCliqueIn_zero G.compl _)
  | 0, X', Y', k' + 1, t' + 1, hfuel, _, _, _, hpot => by
      exfalso
      have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
      obtain ⟨u, _, hu, _, _⟩ := hpot
      have hpos := maskCard_pos_of_isProfile (by omega : 1 ≤ c.d1) hu
      omega
  | fuel + 1, X', Y', k' + 1, t' + 1, hfuel, hdisj, hY'Y, hk_le, hpot => by
      have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
      have hd2 : 2 ≤ c.d2 := kappaCert_d2_ge_two c
      have hmu0 : 0 < c.mu := c.h_param.2.2.1
      have hmu1 : c.mu < 1 := c.h_param.2.2.2.1
      have hlam0 : 0 < c.lam := c.h_param.2.2.2.2.1
      let target := C ^ c.d1 / ((c.lam ^ c.d1) ^ (k' + 1) * (c.mu ^ c.d2) ^ (t' + 1))
      change HasPotentialAtLeast G c.p_star c.d1 c.d2 X' Y' target at hpot
      by_cases hY_le : ((maskCard Y' : Nat) : Rat) ^ c.d1 ≤ target
      · -- Pivot step via Claim 5.1 (`claim_5_1_pivot_dichotomy`):
        obtain ⟨v, hX'v, hstep⟩ := claim_5_1_pivot_dichotomy c G hdisj hY_le hpot
        cases hstep with
        | inl hBlue =>
          let X_B := blueNbrMask G X' v
          have hXB_sub : SubMask X_B X' := fun x hx => by
            dsimp only [X_B, blueNbrMask] at hx; simp only [Bool.and_eq_true] at hx; exact hx.1.1
          have hXB_not_v : X_B v = false := by
            dsimp only [X_B, blueNbrMask]; simp
          have hcard_lt : maskCard X_B < maskCard X' := maskCard_strict_lt hXB_sub hX'v hXB_not_v
          have hdisj_B : DisjointMask X_B Y' := fun x hx => hdisj x (hXB_sub x hx)
          have hmu_target : c.mu ^ c.d2 * target =
              C ^ c.d1 / ((c.lam ^ c.d1) ^ (k' + 1) * (c.mu ^ c.d2) ^ t') := by
            dsimp only [target]
            rw [Rat.pow_succ (c.mu ^ c.d2) t']
            have hmu_ne : c.mu ^ c.d2 ≠ 0 := by
              have := rat_pow_pos hmu0 c.d2
              grind only
            have hrew : (c.lam ^ c.d1) ^ (k' + 1) * ((c.mu ^ c.d2) ^ t' * c.mu ^ c.d2) =
                ((c.lam ^ c.d1) ^ (k' + 1) * (c.mu ^ c.d2) ^ t') * c.mu ^ c.d2 := by grind only
            rw [hrew]
            exact rat_div_cancel_right_factor hmu_ne
          rw [hmu_target] at hBlue
          have ih := weighted_induction_loop c G hC_pos hW1 fuel
            (by omega : maskCard X_B ≤ fuel) hdisj_B hY'Y hk_le hBlue
          cases ih with
          | inl hRedCl =>
            left
            refine hasCliqueIn_mono ?_ hRedCl
            intro u hu
            simp only [Bool.or_eq_true] at hu ⊢
            cases hu with
            | inl h1 => exact Or.inl (hXB_sub u h1)
            | inr h2 => exact Or.inr h2
          | inr hBlueCl =>
            right
            refine hasCliqueIn_extend_pivot hXB_sub hX'v ?_ hBlueCl
            intro u hu
            dsimp only [X_B, blueNbrMask] at hu
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
            have hne : v ≠ u := fun h => hu.1.2 h.symm
            unfold SimpleGraph.compl; dsimp only
            simp [hne, hu.2]
        | inr hRed =>
          let X_R := redNbrMask G X' v
          let Y_R := redPageMask G Y' v
          have hXR_sub : SubMask X_R X' := fun x hx => by
            dsimp only [X_R, redNbrMask] at hx; simp only [Bool.and_eq_true] at hx; exact hx.1
          have hYR_sub : SubMask Y_R Y' := fun y hy => by
            dsimp only [Y_R, redPageMask] at hy; simp only [Bool.and_eq_true] at hy; exact hy.1
          have hXR_not_v : X_R v = false := by
            dsimp only [X_R, redNbrMask]; simp [G.loopless v]
          have hcard_lt : maskCard X_R < maskCard X' := maskCard_strict_lt hXR_sub hX'v hXR_not_v
          have hdisj_R : DisjointMask X_R Y_R := fun x hx => by
            have hY'x : Y' x = false := hdisj x (hXR_sub x hx)
            dsimp only [Y_R, redPageMask]; simp [hY'x]
          have hYRY : SubMask Y_R Y := fun y hy => hY'Y y (hYR_sub y hy)
          have hlam_target : c.lam ^ c.d1 * target =
              C ^ c.d1 / ((c.lam ^ c.d1) ^ k' * (c.mu ^ c.d2) ^ (t' + 1)) := by
            dsimp only [target]
            rw [Rat.pow_succ (c.lam ^ c.d1) k']
            have hlam_ne : c.lam ^ c.d1 ≠ 0 := by
              have := rat_pow_pos hlam0 c.d1
              grind only
            have hrew : ((c.lam ^ c.d1) ^ k' * c.lam ^ c.d1) * (c.mu ^ c.d2) ^ (t' + 1) =
                c.lam ^ c.d1 * ((c.lam ^ c.d1) ^ k' * (c.mu ^ c.d2) ^ (t' + 1)) := by grind only
            rw [hrew]
            exact rat_div_cancel_left_factor hlam_ne
          rw [hlam_target] at hRed
          have ih := weighted_induction_loop c G hC_pos hW1 fuel
            (by omega : maskCard X_R ≤ fuel) hdisj_R hYRY (by omega : k' ≤ k) hRed
          cases ih with
          | inl hRedCl =>
            left
            have hsub_union : SubMask (fun u => X_R u || Y_R u) (fun u => X' u || Y' u) := by
              intro u hu
              simp only [Bool.or_eq_true] at hu ⊢
              cases hu with
              | inl h1 => exact Or.inl (hXR_sub u h1)
              | inr h2 => exact Or.inr (hYR_sub u h2)
            have hv_union : (X' v || Y' v) = true := by simp [hX'v]
            refine hasCliqueIn_extend_pivot hsub_union hv_union ?_ hRedCl
            intro u hu
            simp only [Bool.or_eq_true] at hu
            cases hu with
            | inl h1 =>
              dsimp only [X_R, redNbrMask] at h1
              simp only [Bool.and_eq_true] at h1; exact h1.2
            | inr h2 =>
              dsimp only [Y_R, redPageMask] at h2
              simp only [Bool.and_eq_true] at h2; exact h2.2
          | inr hBlueCl =>
            right
            exact hasCliqueIn_mono hXR_sub hBlueCl
      · -- Stopping case (`target < |Y'|^c.d1`): complete red `K_{k' + 1}` inside `Y'` via `(W1)`:
        left
        have hlt_Y : target < ((maskCard Y' : Nat) : Rat) ^ c.d1 := by grind only
        have hmu_pow_le1 : (c.mu ^ c.d2) ^ (t' + 1) ≤ 1 :=
          rat_pow_le_one
            (rat_pow_nonneg (by grind only) c.d2)
            (rat_pow_le_one (by grind only) (by grind only) c.d2)
            (t' + 1)
        have hmu_pow_pos : 0 < (c.mu ^ c.d2) ^ (t' + 1) :=
          rat_pow_pos (rat_pow_pos hmu0 c.d2) (t' + 1)
        have hlam_pow_pos : 0 < (c.lam ^ c.d1) ^ (k' + 1) :=
          rat_pow_pos (rat_pow_pos hlam0 c.d1) (k' + 1)
        have htarget_ge : (C / c.lam ^ (k' + 1)) ^ c.d1 ≤ target := by
          dsimp only [target]
          have hlam_ne : c.lam ^ (k' + 1) ≠ 0 := by
            have := rat_pow_pos hlam0 (k' + 1)
            grind only
          rw [rat_div_pow C (c.lam ^ (k' + 1)) hlam_ne c.d1,
              ← rat_pow_mul c.lam (k' + 1) c.d1, Nat.mul_comm (k' + 1) c.d1,
              rat_pow_mul c.lam c.d1 (k' + 1)]
          rw [rat_le_div_iff (Rat.mul_pos hlam_pow_pos hmu_pow_pos)]
          have hcan : (C ^ c.d1 / (c.lam ^ c.d1) ^ (k' + 1)) * (c.lam ^ c.d1) ^ (k' + 1) = C ^ c.d1 :=
            rat_div_mul_cancel (by grind only)
          have hm := rat_mul_le_mul_left hmu_pow_le1
            (by have := rat_pow_pos hC_pos c.d1; grind only : 0 ≤ C ^ c.d1)
          have hassoc : (C ^ c.d1 / (c.lam ^ c.d1) ^ (k' + 1)) *
              ((c.lam ^ c.d1) ^ (k' + 1) * (c.mu ^ c.d2) ^ (t' + 1)) =
              ((C ^ c.d1 / (c.lam ^ c.d1) ^ (k' + 1)) * (c.lam ^ c.d1) ^ (k' + 1)) *
              (c.mu ^ c.d2) ^ (t' + 1) := by grind only
          rw [hassoc, hcan]
          grind only
        have hpow_lt : (C / c.lam ^ (k' + 1)) ^ c.d1 < ((maskCard Y' : Nat) : Rat) ^ c.d1 := by
          grind only
        have hbase_lt := rat_lt_of_pow_lt_pow
          (rat_div_nonneg (by grind only) (rat_pow_pos hlam0 (k' + 1)))
          (by exact_mod_cast Nat.zero_le (maskCard Y'))
          hpow_lt
        have hCl_Y' := hW1 (k' + 1) Y' (by omega) hk_le hY'Y (by
          have := (rat_div_lt_iff (rat_pow_pos hlam0 (k' + 1))).mp hbase_lt
          grind only)
        exact hasCliqueIn_mono (fun u hu => by simp [hu]) hCl_Y'

/-- **Theorem 3.2 (`theorem_3_2_weighted_induction`, Kim–Liu Section 3):**
    For any certified `c : KappaCert` (encoding `p, μ ∈ (0, 1)`, `w = c.wn / c.wd > 0`, and
    `0 < λ < κ(p, μ, w)`), there exist `0 < p' < c.p` and `1 ≤ D_wd` (`D_wd = D^{c.wd}`) such that
    for any disjoint non-empty `X, Y`, `k, t ≥ 1`, and `C > 0` satisfying `(W1)` and `(W2)`,
    `X ∪ Y` contains a red `K_k` or `X` contains a blue `K_t`. -/
theorem theorem_3_2_weighted_induction (c : KappaCert) :
    ∃ p' D_wd : Rat,
      0 < p' ∧ p' < c.p ∧ 1 ≤ D_wd ∧
      ∀ {N : Nat} (G : SimpleGraph N) (X Y : Fin N → Bool) (k t : Nat) (C : Rat),
        DisjointMask X Y →
        1 ≤ maskCard X → 1 ≤ maskCard Y →
        1 ≤ k → 1 ≤ t → 0 < C →
        (∀ (i : Nat) (Y' : Fin N → Bool), 1 ≤ i → i ≤ k → SubMask Y' Y →
          C ≤ ((maskCard Y' : Nat) : Rat) * c.lam ^ i → HasCliqueIn G Y' i) →
        p' ≤ bipRedDensity G X Y →
        D_wd * C ^ c.wd ≤
          ((maskCard X : Nat) : Rat) ^ c.wn * ((maskCard Y : Nat) : Rat) ^ c.wd *
            c.lam ^ (c.wd * k) * c.mu ^ (c.wn * t) →
        HasCliqueIn G (fun u => X u || Y u) k ∨ HasCliqueIn G.compl X t := by
  have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
  have hd2 : 2 ≤ c.d2 := kappaCert_d2_ge_two c
  have hM_nat : 2 ≤ c.M := kappaCert_M_ge_two c
  have hp_star_pos : 0 < c.p_star := c.p_star_pos
  have hM_pos : (0 : Rat) < (c.M : Rat) := by exact_mod_cast (by omega : 0 < c.M)
  have h2M_pos : (0 : Rat) < ((2 * c.M : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * c.M)
  let p' := c.p - 1 / ((2 * c.M : Nat) : Rat)
  let D_wd := ((2 * c.M : Nat) : Rat) ^ (c.wd * c.M)
  have hp'_diff : p' - c.p_star = 1 / ((2 * c.M : Nat) : Rat) := by
    dsimp only [p']; unfold KappaCert.p_star KappaCert.M
    have hcast : ((2 * (c.km * c.wn) : Nat) : Rat) = (2 : Rat) * ((c.km * c.wn : Nat) : Rat) := by
      exact_mod_cast rfl
    rw [hcast]
    have hne : ((c.km * c.wn : Nat) : Rat) ≠ 0 := by
      dsimp only [KappaCert.M] at hM_pos
      grind only
    grind only
  have hp'_pos : 0 < p' := by
    have hinv_pos : (0 : Rat) < 1 / ((2 * c.M : Nat) : Rat) := rat_div_pos (by grind only) h2M_pos
    grind only
  have hp'_lt : p' < c.p := by
    dsimp only [p']
    have hinv_pos : (0 : Rat) < 1 / ((2 * c.M : Nat) : Rat) := rat_div_pos (by grind only) h2M_pos
    grind only
  have hD_ge1 : 1 ≤ D_wd := by
    dsimp only [D_wd]
    have h2M_ge1 : (1 : Rat) ≤ ((2 * c.M : Nat) : Rat) := by exact_mod_cast (by omega : 1 ≤ 2 * c.M)
    have hp := rat_pow_le_pow (by grind only) h2M_ge1 (c.wd * c.M)
    rw [rat_one_pow] at hp; exact hp
  refine ⟨p', D_wd, hp'_pos, hp'_lt, hD_ge1, ?_⟩
  intro N G X Y k t C hdisj hX hY _hk _ht hC_pos hW1 hdens hsize
  have hmu0 : 0 < c.mu := c.h_param.2.2.1
  have hlam0 : 0 < c.lam := c.h_param.2.2.2.2.1
  have hdens_pstar : c.p_star ≤ bipRedDensity G X Y := by
    have hinv_pos : (0 : Rat) < 1 / ((2 * c.M : Nat) : Rat) := rat_div_pos (by grind only) h2M_pos
    grind only
  have hunif := uniform_potential_lower G (d1 := c.d1) (d2 := c.d2)
    (by omega) (by omega) hX hY hdens_pstar
  -- Raise `hsize` to power `c.km` (`c.km * c.wd = c.d1`, `c.km * c.wn = c.d2`):
  have hlhs_nn : 0 ≤ D_wd * C ^ c.wd :=
    Rat.mul_nonneg (by grind only) (rat_pow_nonneg (by grind only) c.wd)
  have hsize_km := rat_pow_le_pow hlhs_nn hsize c.km
  have hD_km : D_wd ^ c.km = ((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2) := by
    dsimp only [D_wd]
    rw [← rat_pow_mul]
    have hexp : c.wd * c.M * c.km = c.d1 * c.d2 := by
      unfold KappaCert.d1 KappaCert.d2 KappaCert.M
      ac_rfl
    rw [hexp]
  have hC_km : (C ^ c.wd) ^ c.km = C ^ c.d1 := by
    rw [← rat_pow_mul, Nat.mul_comm c.wd c.km]; rfl
  have hX_km : (((maskCard X : Nat) : Rat) ^ c.wn) ^ c.km = ((maskCard X : Nat) : Rat) ^ c.d2 := by
    rw [← rat_pow_mul, Nat.mul_comm c.wn c.km]; rfl
  have hY_km : (((maskCard Y : Nat) : Rat) ^ c.wd) ^ c.km = ((maskCard Y : Nat) : Rat) ^ c.d1 := by
    rw [← rat_pow_mul, Nat.mul_comm c.wd c.km]; rfl
  have hlam_km : (c.lam ^ (c.wd * k)) ^ c.km = (c.lam ^ c.d1) ^ k := by
    rw [← rat_pow_mul, ← rat_pow_mul]
    have hexp : c.wd * k * c.km = c.d1 * k := by unfold KappaCert.d1; ac_rfl
    rw [hexp]
  have hmu_km : (c.mu ^ (c.wn * t)) ^ c.km = (c.mu ^ c.d2) ^ t := by
    rw [← rat_pow_mul, ← rat_pow_mul]
    have hexp : c.wn * t * c.km = c.d2 * t := by unfold KappaCert.d2; ac_rfl
    rw [hexp]
  rw [rat_mul_pow, rat_mul_pow, rat_mul_pow, rat_mul_pow,
      hD_km, hC_km, hX_km, hY_km, hlam_km, hmu_km] at hsize_km
  have hden_pos : 0 < (c.lam ^ c.d1) ^ k * (c.mu ^ c.d2) ^ t :=
    Rat.mul_pos (rat_pow_pos (rat_pow_pos hlam0 c.d1) k) (rat_pow_pos (rat_pow_pos hmu0 c.d2) t)
  have hD_pos : 0 < ((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2) := rat_pow_pos h2M_pos (c.d1 * c.d2)
  have htarget_le_unif :
      C ^ c.d1 / ((c.lam ^ c.d1) ^ k * (c.mu ^ c.d2) ^ t) ≤
        (bipRedDensity G X Y - c.p_star) ^ (c.d1 * c.d2) *
          ((maskCard X : Nat) : Rat) ^ c.d2 * ((maskCard Y : Nat) : Rat) ^ c.d1 := by
    rw [rat_div_le_iff hden_pos]
    apply rat_le_of_mul_le_mul_left hD_pos
    have hdiff_ge : 1 / ((2 * c.M : Nat) : Rat) ≤ bipRedDensity G X Y - c.p_star := by grind only
    have hpow_ge : (1 / ((2 * c.M : Nat) : Rat)) ^ (c.d1 * c.d2) ≤
        (bipRedDensity G X Y - c.p_star) ^ (c.d1 * c.d2) :=
      rat_pow_le_pow (rat_div_nonneg (by grind only) h2M_pos) hdiff_ge (c.d1 * c.d2)
    have hcancel : ((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2) *
        (1 / ((2 * c.M : Nat) : Rat)) ^ (c.d1 * c.d2) = 1 := by
      rw [rat_div_pow 1 ((2 * c.M : Nat) : Rat) (by grind only) (c.d1 * c.d2), rat_one_pow]
      have hne : ((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2) ≠ 0 := by grind only
      grind only
    have hXY_nn : 0 ≤ ((maskCard X : Nat) : Rat) ^ c.d2 * ((maskCard Y : Nat) : Rat) ^ c.d1 *
        ((c.lam ^ c.d1) ^ k * (c.mu ^ c.d2) ^ t) :=
      Rat.mul_nonneg
        (Rat.mul_nonneg
          (rat_pow_nonneg (by exact_mod_cast Nat.zero_le (maskCard X)) c.d2)
          (rat_pow_nonneg (by exact_mod_cast Nat.zero_le (maskCard Y)) c.d1))
        (by grind only)
    have hm1 := rat_mul_le_mul_left hpow_ge (by grind only : 0 ≤ ((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2))
    rw [hcancel] at hm1
    have hm2 := rat_mul_le_mul_right hm1 hXY_nn
    have hrhs_assoc : (((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2) *
        (bipRedDensity G X Y - c.p_star) ^ (c.d1 * c.d2)) *
        (((maskCard X : Nat) : Rat) ^ c.d2 * ((maskCard Y : Nat) : Rat) ^ c.d1 *
          ((c.lam ^ c.d1) ^ k * (c.mu ^ c.d2) ^ t)) =
        ((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2) *
        (((bipRedDensity G X Y - c.p_star) ^ (c.d1 * c.d2) *
          ((maskCard X : Nat) : Rat) ^ c.d2 * ((maskCard Y : Nat) : Rat) ^ c.d1) *
          ((c.lam ^ c.d1) ^ k * (c.mu ^ c.d2) ^ t)) := by grind only
    have hlhs_assoc : 1 * (((maskCard X : Nat) : Rat) ^ c.d2 * ((maskCard Y : Nat) : Rat) ^ c.d1 *
        ((c.lam ^ c.d1) ^ k * (c.mu ^ c.d2) ^ t)) =
        ((maskCard X : Nat) : Rat) ^ c.d2 * ((maskCard Y : Nat) : Rat) ^ c.d1 *
          (c.lam ^ c.d1) ^ k * (c.mu ^ c.d2) ^ t := by grind only
    rw [hrhs_assoc, hlhs_assoc] at hm2
    exact Rat.le_trans hsize_km hm2
  have hpot_init := hasPotentialAtLeast_mono htarget_le_unif hunif
  exact weighted_induction_loop c G hC_pos hW1 (maskCard X)
    (Nat.le_refl _) hdisj (fun _ h => h) (Nat.le_refl k) hpot_init

/-! ## Section 3: Admissible Pairs (Definition 4.1), Corollary 4.3, and Corollary 4.5 -/

/-- **Definition 4.1 (`AdmissiblePair`, Kim–Liu Section 4.1):**
    $(\sigma, \tau) \in (0, 1)^2$ is admissible if there exists $C \ge 1$ such that
    every 2-coloring of $K_N$ with $N \sigma^i \tau^j \ge C$ ($i, j \ge 1$) contains a red $K_i$
    or a blue $K_j$. -/
def AdmissiblePair (σ τ : Rat) : Prop :=
  0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧
  ∃ C : Rat, 1 ≤ C ∧
    ∀ (N i j : Nat), 1 ≤ i → 1 ≤ j →
      C ≤ (N : Rat) * σ ^ i * τ ^ j →
      ∀ G : SimpleGraph N, HasClique G i ∨ HasClique G.compl j

theorem admissible_symm {σ τ : Rat} (h : AdmissiblePair σ τ) : AdmissiblePair τ σ := by
  obtain ⟨hσ0, hσ1, hτ0, hτ1, C, hC1, hRam⟩ := h
  refine ⟨hτ0, hτ1, hσ0, hσ1, C, hC1, ?_⟩
  intro N i j hi hj hN G
  have hcomm : (N : Rat) * τ ^ i * σ ^ j = (N : Rat) * σ ^ j * τ ^ i := by grind only
  rw [hcomm] at hN
  cases hRam N j i hj hi hN G.compl with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl (hasClique_compl_compl h2)

theorem admissible_erdos_szekeres {lam : Rat} (h0 : 0 < lam) (h1 : lam < 1) :
    AdmissiblePair lam (1 - lam) := by
  refine ⟨h0, h1, by grind only, by grind only, 1, Rat.le_refl, ?_⟩
  intro N i j hi hj hN G
  have hassoc : (N : Rat) * lam ^ i * (1 - lam) ^ j = (N : Rat) * (lam ^ i * (1 - lam) ^ j) := by
    grind only
  rw [hassoc] at hN
  exact erdos_szekeres_two_color hi hj h0 h1 hN G

/-- **Corollary 4.3 (`corollary_4_3_pair_bound`, Kim–Liu Section 4.1):**
    Combining Lemma 4.2 (`lemma_4_2_balanced_cut`), Theorem 3.2 (`theorem_3_2_weighted_induction`),
    and an admissible pair `(c.lam, ν)`. -/
theorem corollary_4_3_pair_bound (c : KappaCert) {ν : Rat} (hadm : AdmissiblePair c.lam ν) :
    ∃ p' C1_pow : Rat,
      0 < p' ∧ p' < c.p ∧ (3 : Rat) ^ (c.wn + c.wd) ≤ C1_pow ∧
      ∀ (N i j : Nat), 1 ≤ i → 1 ≤ j →
        C1_pow ≤ (N : Rat) ^ (c.wn + c.wd) * c.lam ^ (c.wd * i) * (ν ^ c.wd * c.mu ^ c.wn) ^ j →
        ∀ G : SimpleGraph N, p' ≤ graphRedDensity G → HasClique G i ∨ HasClique G.compl j := by
  obtain ⟨hlam0, hlam1, hν0, hν1, C, hC1, hRam⟩ := hadm
  obtain ⟨p', D_wd, hp'0, hp'1, hD1, hThm32⟩ := theorem_3_2_weighted_induction c
  have hmu0 : 0 < c.mu := c.h_param.2.2.1
  have hmu1 : c.mu < 1 := c.h_param.2.2.2.1
  have hwn1 : 1 ≤ c.wn := c.h_nat.1
  have hwd1 : 1 ≤ c.wd := c.h_nat.2.1
  let C1_pow := (3 : Rat) ^ (c.wn + c.wd) * D_wd * C ^ c.wd
  have hDC_ge1 : 1 ≤ D_wd * C ^ c.wd := by
    have hCp1 : 1 ≤ C ^ c.wd := by
      have hp := rat_pow_le_pow (by grind only) hC1 c.wd
      rw [rat_one_pow] at hp; exact hp
    have hm := rat_mul_le_mul hD1 hCp1 (by grind only) (by grind only)
    grind only
  have hC1_ge : (3 : Rat) ^ (c.wn + c.wd) ≤ C1_pow := by
    dsimp only [C1_pow]
    have h3p_pos : (0 : Rat) < (3 : Rat) ^ (c.wn + c.wd) := rat_pow_pos (by grind only) _
    have hm := rat_mul_le_mul_left hDC_ge1 (by grind only : (0 : Rat) ≤ (3 : Rat) ^ (c.wn + c.wd))
    grind only
  refine ⟨p', C1_pow, hp'0, hp'1, hC1_ge, ?_⟩
  intro N i j hi hj hN_bound G hdens
  -- Show `N ≥ 3` (in particular `2 ≤ N`):
  have hfac_lt1 : c.lam ^ (c.wd * i) * (ν ^ c.wd * c.mu ^ c.wn) ^ j < 1 := by
    have h1 : c.lam ^ (c.wd * i) < 1 := by
      have h := rat_pow_lt_pow (by grind only) hlam1 (Nat.mul_le_mul hwd1 hi)
      rw [rat_one_pow] at h; exact h
    have h2 : (ν ^ c.wd * c.mu ^ c.wn) ^ j ≤ 1 := by
      have hνp : ν ^ c.wd ≤ 1 := rat_pow_le_one (by grind only) (by grind only) c.wd
      have hμp : c.mu ^ c.wn ≤ 1 := rat_pow_le_one (by grind only) (by grind only) c.wn
      have hprod1 : ν ^ c.wd * c.mu ^ c.wn ≤ 1 := by
        have hm := rat_mul_le_mul hνp hμp (rat_pow_nonneg (by grind only) c.wd) (by grind only)
        grind only
      exact rat_pow_le_one
        (Rat.mul_nonneg (rat_pow_nonneg (by grind only) c.wd) (rat_pow_nonneg (by grind only) c.wn))
        hprod1 j
    have hm := rat_mul_le_mul (by grind only : c.lam ^ (c.wd * i) ≤ c.lam ^ (c.wd * i)) h2
      (rat_pow_nonneg (by grind only) _) (by grind only)
    grind only
  have hN_pow_gt : (3 : Rat) ^ (c.wn + c.wd) < (N : Rat) ^ (c.wn + c.wd) := by
    have hN_nn : (0 : Rat) ≤ (N : Rat) ^ (c.wn + c.wd) :=
      rat_pow_nonneg (by exact_mod_cast Nat.zero_le N) _
    have hN_pos : (0 : Rat) < (N : Rat) ^ (c.wn + c.wd) := by
      exact Classical.byContradiction fun hnot => by
        have hz : (N : Rat) ^ (c.wn + c.wd) = 0 := by grind only
        rw [hz] at hN_bound
        have h3p := rat_pow_pos (by grind only : (0 : Rat) < 3) (c.wn + c.wd)
        grind only
    have hm := rat_mul_lt_mul_left hfac_lt1 hN_pos
    have hassoc : (N : Rat) ^ (c.wn + c.wd) * (c.lam ^ (c.wd * i) * (ν ^ c.wd * c.mu ^ c.wn) ^ j) =
        (N : Rat) ^ (c.wn + c.wd) * c.lam ^ (c.wd * i) * (ν ^ c.wd * c.mu ^ c.wn) ^ j := by grind only
    rw [hassoc] at hm
    grind only
  have hN_gt3 : (3 : Rat) < (N : Rat) :=
    rat_lt_of_pow_lt_pow (by grind only) (by exact_mod_cast Nat.zero_le N) hN_pow_gt
  have hN_ge2 : 2 ≤ N := by
    have hnat : 3 < N := by exact_mod_cast hN_gt3
    omega
  obtain ⟨X, Y, hdisj, _, hX1, hY1, h3X, h3Y, hbip⟩ := lemma_4_2_balanced_cut hN_ge2 G hdens
  by_cases hBlueY : HasCliqueIn G.compl Y j
  · exact Or.inr (hasClique_of_hasCliqueIn hBlueY)
  · let C_page := C / ν ^ j
    have hνj_pos : 0 < ν ^ j := rat_pow_pos hν0 j
    have hCpage_pos : 0 < C_page := rat_div_pos (by grind only) hνj_pos
    have hW1 : ∀ (m : Nat) (Y' : Fin N → Bool), 1 ≤ m → m ≤ i → SubMask Y' Y →
        C_page ≤ ((maskCard Y' : Nat) : Rat) * c.lam ^ m → HasCliqueIn G Y' m := by
      intro m Y' hm1 _ hY'Y hcard
      dsimp only [C_page] at hcard
      have hClim : C ≤ ((maskCard Y' : Nat) : Rat) * c.lam ^ m * ν ^ j :=
        (rat_div_le_iff hνj_pos).mp hcard
      cases hRam (maskCard Y') m j hm1 hj hClim (G.induced Y') with
      | inl hRedInd => exact hasCliqueIn_of_induced G Y' hRedInd
      | inr hBlueInd =>
        exfalso
        exact hBlueY (hasCliqueIn_mono hY'Y (hasCliqueIn_compl_induced G Y' hBlueInd))
    have h3X_rat : (N : Rat) ≤ 3 * ((maskCard X : Nat) : Rat) := by exact_mod_cast h3X
    have h3Y_rat : (N : Rat) ≤ 3 * ((maskCard Y : Nat) : Rat) := by exact_mod_cast h3Y
    have hN_nn : (0 : Rat) ≤ (N : Rat) := by exact_mod_cast Nat.zero_le N
    have hX_pow : (N : Rat) ^ c.wn ≤ (3 : Rat) ^ c.wn * ((maskCard X : Nat) : Rat) ^ c.wn := by
      have hp := rat_pow_le_pow hN_nn h3X_rat c.wn
      rw [rat_mul_pow] at hp; exact hp
    have hY_pow : (N : Rat) ^ c.wd ≤ (3 : Rat) ^ c.wd * ((maskCard Y : Nat) : Rat) ^ c.wd := by
      have hp := rat_pow_le_pow hN_nn h3Y_rat c.wd
      rw [rat_mul_pow] at hp; exact hp
    have hN_split : (N : Rat) ^ (c.wn + c.wd) ≤
        (3 : Rat) ^ (c.wn + c.wd) *
          (((maskCard X : Nat) : Rat) ^ c.wn * ((maskCard Y : Nat) : Rat) ^ c.wd) := by
      rw [rat_pow_add (N : Rat) c.wn c.wd, rat_pow_add (3 : Rat) c.wn c.wd]
      have hm := rat_mul_le_mul hX_pow hY_pow
        (rat_pow_nonneg hN_nn c.wn)
        (Rat.mul_nonneg (rat_pow_nonneg (by grind only) c.wd)
          (rat_pow_nonneg (by exact_mod_cast Nat.zero_le (maskCard Y)) c.wd))
      grind only
    have hsize : D_wd * C_page ^ c.wd ≤
        ((maskCard X : Nat) : Rat) ^ c.wn * ((maskCard Y : Nat) : Rat) ^ c.wd *
          c.lam ^ (c.wd * i) * c.mu ^ (c.wn * j) := by
      dsimp only [C_page]
      have hνj_ne : ν ^ j ≠ 0 := by grind only
      rw [rat_div_pow C (ν ^ j) hνj_ne c.wd,
          ← rat_pow_mul ν j c.wd, Nat.mul_comm j c.wd, rat_pow_mul ν c.wd j]
      have hνwdj_pos : 0 < (ν ^ c.wd) ^ j := rat_pow_pos (rat_pow_pos hν0 c.wd) j
      have h3p_pos : 0 < (3 : Rat) ^ (c.wn + c.wd) := rat_pow_pos (by grind only) _
      apply rat_le_of_mul_le_mul_left h3p_pos
      apply rat_le_of_mul_le_mul_right hνwdj_pos
      have hνwdj_ne : (ν ^ c.wd) ^ j ≠ 0 := by grind only
      have hcan := rat_div_mul_cancel (a := C ^ c.wd) hνwdj_ne
      have hlhs_eq : ((3 : Rat) ^ (c.wn + c.wd) * (D_wd * (C ^ c.wd / (ν ^ c.wd) ^ j))) * (ν ^ c.wd) ^ j =
          C1_pow := by
        dsimp only [C1_pow]; grind only
      rw [hlhs_eq]
      have hfac_pos : 0 < c.lam ^ (c.wd * i) * (ν ^ c.wd * c.mu ^ c.wn) ^ j :=
        Rat.mul_pos (rat_pow_pos hlam0 _)
          (rat_pow_pos (Rat.mul_pos (rat_pow_pos hν0 c.wd) (rat_pow_pos hmu0 c.wn)) j)
      have hm := rat_mul_le_mul_right hN_split (by grind only : 0 ≤ c.lam ^ (c.wd * i) * (ν ^ c.wd * c.mu ^ c.wn) ^ j)
      have hrhs_eq : ((3 : Rat) ^ (c.wn + c.wd) *
          (((maskCard X : Nat) : Rat) ^ c.wn * ((maskCard Y : Nat) : Rat) ^ c.wd)) *
          (c.lam ^ (c.wd * i) * (ν ^ c.wd * c.mu ^ c.wn) ^ j) =
          ((3 : Rat) ^ (c.wn + c.wd) *
            (((maskCard X : Nat) : Rat) ^ c.wn * ((maskCard Y : Nat) : Rat) ^ c.wd *
              c.lam ^ (c.wd * i) * c.mu ^ (c.wn * j))) *
          (ν ^ c.wd) ^ j := by
        rw [rat_mul_pow (ν ^ c.wd) (c.mu ^ c.wn) j, ← rat_pow_mul c.mu c.wn j]
        grind only
      have hlhs2 : (N : Rat) ^ (c.wn + c.wd) * (c.lam ^ (c.wd * i) * (ν ^ c.wd * c.mu ^ c.wn) ^ j) =
          (N : Rat) ^ (c.wn + c.wd) * c.lam ^ (c.wd * i) * (ν ^ c.wd * c.mu ^ c.wn) ^ j := by grind only
      rw [hrhs_eq, hlhs2] at hm
      exact Rat.le_trans hN_bound hm
    cases hThm32 G X Y i j C_page hdisj hX1 hY1 hi hj hCpage_pos hW1 hbip hsize with
    | inl hRedCl => exact Or.inl (hasClique_of_hasCliqueIn hRedCl)
    | inr hBlueCl => exact Or.inr (hasClique_of_hasCliqueIn hBlueCl)

/-- **Equation (13) (`diagonal_bound_of_cert`, Kim–Liu Section 4.1):**
    For any `c : KappaCert` with `c.p = 1 / 2`, any admissible pair `(c.lam, ν)`, and any rational
    base `B_target = num / den > 1` satisfying `1 < B_target ^ (c.wn + c.wd) * (c.lam ^ c.wd * ν ^ c.wd * c.mu ^ c.wn)`,
    there exists `K₀ ≥ 1` such that `R(k, k) ≤ (num / den)^k` for all `k ≥ K₀`. -/
theorem diagonal_bound_of_cert (c : KappaCert) (hp_half : c.p = (1 : Rat) / 2)
    {ν : Rat} (hadm : AdmissiblePair c.lam ν)
    {num den : Nat} (hden : 1 ≤ den) (hgt1 : den < num)
    (hbase : 1 < (((num : Rat) / (den : Rat)) ^ (c.wn + c.wd)) *
      (c.lam ^ c.wd * (ν ^ c.wd * c.mu ^ c.wn))) :
    ∃ K₀ : Nat, 1 ≤ K₀ ∧
      ∀ (k N : Nat), K₀ ≤ k →
        den ^ k * N ≥ num ^ k →
        ∀ G : SimpleGraph N, HasClique G k ∨ HasClique G.compl k := by
  obtain ⟨p', C1_pow, hp'0, hp'1, hC1_ge, hCor43⟩ := corollary_4_3_pair_bound c hadm
  rw [hp_half] at hp'1
  have hlam0 : 0 < c.lam := hadm.1
  have hν0 : 0 < ν := hadm.2.2.1
  have hmu0 : 0 < c.mu := c.h_param.2.2.1
  let B_tgt := (num : Rat) / (den : Rat)
  let α := c.lam ^ c.wd * (ν ^ c.wd * c.mu ^ c.wn)
  have hα_pos : 0 < α :=
    Rat.mul_pos (rat_pow_pos hlam0 c.wd)
      (Rat.mul_pos (rat_pow_pos hν0 c.wd) (rat_pow_pos hmu0 c.wn))
  have hα_ne : α ≠ 0 := by grind only
  have hden_pos : (0 : Rat) < (den : Rat) := by exact_mod_cast (by omega : 0 < den)
  have hBtgt_gt1 : 1 < B_tgt := by
    dsimp only [B_tgt]
    rw [rat_lt_div_iff hden_pos]
    have hlt_rat : (den : Rat) < (num : Rat) := by exact_mod_cast hgt1
    grind only
  have hBraw_pos : 0 < 1 / α := rat_div_pos (by grind only) hα_pos
  have hBraw_lt : 1 / α < B_tgt ^ (c.wn + c.wd) := by
    rw [rat_div_lt_iff hα_pos]
    exact hbase
  have hC1_ge1 : 1 ≤ C1_pow := by
    have h3_ge1 : (1 : Rat) ≤ (3 : Rat) ^ (c.wn + c.wd) := by
      have hp := rat_pow_le_pow (by grind only) (by grind only : (1 : Rat) ≤ 3) (c.wn + c.wd)
      rw [rat_one_pow] at hp; exact hp
    exact Rat.le_trans h3_ge1 hC1_ge
  obtain ⟨K₀, hK0_pos, habsorb⟩ := absorb_const_base hC1_ge1 hBraw_pos hBraw_lt
  refine ⟨K₀, hK0_pos, ?_⟩
  intro k N hk hN_nat G
  have hk1 : 1 ≤ k := by omega
  -- Convert `den ^ k * N ≥ num ^ k` to `B_tgt ^ k ≤ (N : Rat)`:
  have hN_rat_mul : ((num : Rat) ^ k) ≤ ((den : Rat) ^ k) * (N : Rat) := by
    have hcast : ((num ^ k : Nat) : Rat) ≤ ((den ^ k * N : Nat) : Rat) := by exact_mod_cast hN_nat
    have h1 : ((num ^ k : Nat) : Rat) = (num : Rat) ^ k := by exact_mod_cast rfl
    have h2 : ((den ^ k * N : Nat) : Rat) = (den : Rat) ^ k * (N : Rat) := by exact_mod_cast rfl
    rw [h1, h2] at hcast; exact hcast
  have hBtgt_le_N : B_tgt ^ k ≤ (N : Rat) := by
    dsimp only [B_tgt]
    rw [rat_div_pow (num : Rat) (den : Rat) (by grind only) k,
        rat_div_le_iff (rat_pow_pos hden_pos k)]
    grind only
  have hBtgt_pow : (B_tgt ^ (c.wn + c.wd)) ^ k ≤ (N : Rat) ^ (c.wn + c.wd) := by
    rw [← rat_pow_mul, Nat.mul_comm (c.wn + c.wd) k, rat_pow_mul]
    exact rat_pow_le_pow (rat_pow_nonneg (by grind only) k) hBtgt_le_N (c.wn + c.wd)
  have habs_k := Rat.le_trans (habsorb k hk) hBtgt_pow
  rw [rat_div_pow 1 α hα_ne k, rat_one_pow] at habs_k
  have hαk_pos : 0 < α ^ k := rat_pow_pos hα_pos k
  have hαk_ne : α ^ k ≠ 0 := by grind only
  have hC1_le : C1_pow ≤ (N : Rat) ^ (c.wn + c.wd) * c.lam ^ (c.wd * k) * (ν ^ c.wd * c.mu ^ c.wn) ^ k := by
    have hm := rat_mul_le_mul_right habs_k (by grind only : 0 ≤ α ^ k)
    have hlhs : (C1_pow * (1 / α ^ k)) * α ^ k = C1_pow := by
      have h1 : (1 / α ^ k) * α ^ k = 1 := rat_div_mul_cancel hαk_ne
      grind only
    have hrhs : α ^ k = c.lam ^ (c.wd * k) * (ν ^ c.wd * c.mu ^ c.wn) ^ k := by
      dsimp only [α]
      rw [rat_mul_pow, ← rat_pow_mul c.lam c.wd k]
    rw [hlhs, hrhs] at hm
    grind only
  -- Also `N ≥ 2` since `(N : Rat) ≥ B_tgt ^ k ≥ B_tgt ^ 1 = B_tgt > 1`:
  have hN_gt1 : (1 : Rat) < (N : Rat) := by
    have h1 : 1 < B_tgt ^ k := by
      have hp := rat_pow_lt_pow (by grind only) hBtgt_gt1 hk1
      rw [rat_one_pow] at hp; exact hp
    grind only
  have hN_ge2 : 2 ≤ N := by
    have hnat : 1 < N := by exact_mod_cast hN_gt1
    omega
  have hsum_dens := graphRedDensity_add_compl hN_ge2 G
  by_cases hred_half : (1 : Rat) / 2 ≤ graphRedDensity G
  · exact hCor43 N k k hk1 hk1 hC1_le G (by grind only)
  · have hblue_half : (1 : Rat) / 2 ≤ graphRedDensity G.compl := by grind only
    cases hCor43 N k k hk1 hk1 hC1_le G.compl (by grind only) with
    | inl h1 => exact Or.inr h1
    | inr h2 => exact Or.inl (hasClique_compl_compl h2)

/-- **Corollary 4.5 (`kim_liu_corollary_4_5_ramsey_3_628`, Kim–Liu Section 4.2):**
    For every sufficiently large integer $k$, $R(k, k) \le 3.628^k$ (`907 / 250 = 3.628`). -/
theorem kim_liu_corollary_4_5_ramsey_3_628 :
    ∃ K₀ : Nat, 1 ≤ K₀ ∧
      ∀ (k N : Nat), K₀ ≤ k →
        250 ^ k * N ≥ 907 ^ k →
        ∀ G : SimpleGraph N, HasClique G k ∨ HasClique G.compl k := by
  have hadm : AdmissiblePair cor4_5_cert.lam ((4 : Rat) / 5) := by
    have h := admissible_erdos_szekeres (lam := (1 : Rat) / 5) (by grind only) (by grind only)
    have heq1 : (1 : Rat) - (1 : Rat) / 5 = (4 : Rat) / 5 := by grind only
    rw [heq1] at h
    exact h
  refine diagonal_bound_of_cert cor4_5_cert rfl hadm (num := 907) (den := 250)
    (by decide) (by decide) ?_
  change (1 : Rat) < (((907 : Rat) / 250) ^ 2) *
    (((1 : Rat) / 5) ^ 1 * (((4 : Rat) / 5) ^ 1 * ((19 : Rat) / 40) ^ 1))
  rw [rat_div_pow 907 250 (by grind only) 2]
  have hnum : (((907 : Rat) ^ 2 / (250 : Rat) ^ 2)) *
      (((1 : Rat) / 5) ^ 1 * (((4 : Rat) / 5) ^ 1 * ((19 : Rat) / 40) ^ 1)) =
      ((907 ^ 2 * 4 * 19 : Nat) : Rat) / ((250 ^ 2 * 5 * 5 * 40 : Nat) : Rat) := by
    have hc1 : ((907 ^ 2 * 4 * 19 : Nat) : Rat) = (907 : Rat) ^ 2 * 4 * 19 := by exact_mod_cast rfl
    have hc2 : ((250 ^ 2 * 5 * 5 * 40 : Nat) : Rat) = (250 : Rat) ^ 2 * 5 * 5 * 40 := by exact_mod_cast rfl
    rw [hc1, hc2, rat_pow_one_eq, rat_pow_one_eq, rat_pow_one_eq]
    grind only
  rw [hnum]
  have hden_pos : (0 : Rat) < ((250 ^ 2 * 5 * 5 * 40 : Nat) : Rat) := by
    exact_mod_cast (by decide : 0 < 250 ^ 2 * 5 * 5 * 40)
  rw [rat_lt_div_iff hden_pos, Rat.one_mul]
  exact_mod_cast (by decide : 250 ^ 2 * 5 * 5 * 40 < 907 ^ 2 * 4 * 19)

/-! ## Section 4: Lemma 4.6 (`lemma_4_6_degree_admissible`), Lemma 4.7, and Theorem 1.1 -/

/-- Inductive step of Lemma 4.6 on `i + j ≤ fuel` with additive shift `A`. -/
theorem degree_admissible_loop {σ τ C A : Rat}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hC1 : 1 ≤ C) (hA0 : 0 < A)
    (hAσ : σ ≤ A * (1 - σ)) (hAτ : τ ≤ A * (1 - τ))
    (hmid : ∀ (N i j : Nat), 2 ≤ i → 2 ≤ j →
      C ≤ (N : Rat) * σ ^ i * τ ^ j →
      ∀ G : SimpleGraph N, graphRedDensity G < σ → graphRedDensity G.compl < τ →
        HasClique G i ∨ HasClique G.compl j) :
    ∀ (fuel N i j : Nat),
      1 ≤ i → 1 ≤ j → i + j ≤ fuel →
      C + A ≤ ((N : Rat) + A) * σ ^ i * τ ^ j →
      ∀ G : SimpleGraph N, HasClique G i ∨ HasClique G.compl j
  | 0, _, i, j, hi, hj, hfuel, _, _ => by omega
  | fuel + 1, N, i, j, hi, hj, hfuel, hN_bound, G => by
      have hprod_pos : 0 < σ ^ i * τ ^ j := Rat.mul_pos (rat_pow_pos hσ0 i) (rat_pow_pos hτ0 j)
      have hprod_lt1 : σ ^ i * τ ^ j < 1 := by
        have h1 : σ ^ i < 1 := by
          have hp := rat_pow_lt_pow (by grind only) hσ1 hi
          rw [rat_one_pow] at hp; exact hp
        have h2 : τ ^ j ≤ 1 := rat_pow_le_one (by grind only) (by grind only) j
        have hm := rat_mul_le_mul (by grind only : σ ^ i ≤ σ ^ i) h2
          (rat_pow_nonneg (by grind only) i) (by grind only)
        grind only
      -- `N ≥ 1` (since `N = 0` gives `A * (σ^i * τ^j) < A < C + A`):
      have hN1 : 1 ≤ N := by
        exact Classical.byContradiction fun h0 => by
          have hNz : N = 0 := by omega
          subst hNz
          have hc0 : ((0 : Nat) : Rat) = 0 := by exact_mod_cast rfl
          rw [hc0] at hN_bound
          have hm := rat_mul_lt_mul_left hprod_lt1 hA0
          have hassoc : (0 + A) * σ ^ i * τ ^ j = A * (σ ^ i * τ ^ j) := by grind only
          rw [hassoc] at hN_bound
          grind only
      by_cases hi1 : i = 1
      · subst hi1
        exact Or.inl (hasClique_of_hasCliqueIn (hasCliqueIn_one G (by rw [maskCard_full]; exact hN1)))
      · by_cases hj1 : j = 1
        · subst hj1
          exact Or.inr (hasClique_of_hasCliqueIn (hasCliqueIn_one G.compl (by rw [maskCard_full]; exact hN1)))
        · have hi2 : 2 ≤ i := by omega
          have hj2 : 2 ≤ j := by omega
          -- `N ≥ 2` (since `N ≤ 1` gives `(1 + A) * (σ^i * τ^j) < 1 + A ≤ C + A`):
          have hN2 : 2 ≤ N := by
            exact Classical.byContradiction fun h1 => by
              have hNeq1 : N = 1 := by omega
              subst hNeq1
              have hc1 : ((1 : Nat) : Rat) = 1 := by exact_mod_cast rfl
              rw [hc1] at hN_bound
              have hm := rat_mul_lt_mul_left hprod_lt1 (by grind only : 0 < 1 + A)
              have hassoc : (1 + A) * σ ^ i * τ ^ j = (1 + A) * (σ ^ i * τ ^ j) := by grind only
              rw [hassoc] at hN_bound
              grind only
          have hNm1_cast : (((N - 1 : Nat) : Rat)) = (N : Rat) - 1 := by
            have hnat : (N - 1) + 1 = N := by omega
            have hrat : (((N - 1 : Nat) : Rat)) + 1 = (N : Rat) := by exact_mod_cast hnat
            grind only
          by_cases hred_ge : σ ≤ graphRedDensity G
          · -- Dense Red case: pass to red neighborhood of high-degree vertex `v`:
            obtain ⟨v, hv_deg⟩ := exists_vertex_redDeg_ge hN2 G hred_ge
            rw [hNm1_cast] at hv_deg
            let S_R : Fin N → Bool := fun u => G.adj v u
            change σ * ((N : Rat) - 1) ≤ ((maskCard S_R : Nat) : Rat) at hv_deg
            have hstep_N : σ * ((N : Rat) + A) ≤ ((maskCard S_R : Nat) : Rat) + A := by grind only
            have hpow_i : σ ^ i = σ * σ ^ (i - 1) := by
              have hi_eq : i = (i - 1) + 1 := by omega
              conv => lhs; rw [hi_eq]
              rw [Rat.pow_succ]; grind only
            have hbound_sub : C + A ≤ (((maskCard S_R : Nat) : Rat) + A) * σ ^ (i - 1) * τ ^ j := by
              have hfac_nn : 0 ≤ σ ^ (i - 1) * τ ^ j :=
                Rat.mul_nonneg (rat_pow_nonneg (by grind only) _) (rat_pow_nonneg (by grind only) _)
              have hm := rat_mul_le_mul_right hstep_N hfac_nn
              have hlhs : (σ * ((N : Rat) + A)) * (σ ^ (i - 1) * τ ^ j) =
                  ((N : Rat) + A) * σ ^ i * τ ^ j := by
                rw [hpow_i]; grind only
              have hrhs : (((maskCard S_R : Nat) : Rat) + A) * (σ ^ (i - 1) * τ ^ j) =
                  (((maskCard S_R : Nat) : Rat) + A) * σ ^ (i - 1) * τ ^ j := by grind only
              rw [hlhs, hrhs] at hm
              exact Rat.le_trans hN_bound hm
            cases degree_admissible_loop hσ0 hσ1 hτ0 hτ1 hC1 hA0 hAσ hAτ hmid
                fuel (maskCard S_R) (i - 1) j (by omega) hj (by omega) hbound_sub (G.induced S_R) with
            | inl hRedSub =>
              left
              have hcl_in := hasCliqueIn_of_induced G S_R hRedSub
              have hext := hasCliqueIn_extend_pivot (S := fun _ => true) (S' := S_R)
                (fun _ _ => rfl) (v := v) rfl (fun _ hu => hu) hcl_in
              have hi_eq : (i - 1) + 1 = i := by omega
              rw [hi_eq] at hext
              exact hext
            | inr hBlueSub =>
              right
              exact hasClique_of_hasCliqueIn (hasCliqueIn_compl_induced G S_R hBlueSub)
          · by_cases hblue_ge : τ ≤ graphRedDensity G.compl
            · -- Dense Blue case: pass to blue neighborhood of high-degree vertex `v`:
              obtain ⟨v, hv_deg⟩ := exists_vertex_redDeg_ge hN2 G.compl hblue_ge
              rw [hNm1_cast] at hv_deg
              let S_B : Fin N → Bool := fun u => G.compl.adj v u
              change τ * ((N : Rat) - 1) ≤ ((maskCard S_B : Nat) : Rat) at hv_deg
              have hstep_N : τ * ((N : Rat) + A) ≤ ((maskCard S_B : Nat) : Rat) + A := by grind only
              have hpow_j : τ ^ j = τ * τ ^ (j - 1) := by
                have hj_eq : j = (j - 1) + 1 := by omega
                conv => lhs; rw [hj_eq]
                rw [Rat.pow_succ]; grind only
              have hbound_sub : C + A ≤ (((maskCard S_B : Nat) : Rat) + A) * σ ^ i * τ ^ (j - 1) := by
                have hfac_nn : 0 ≤ σ ^ i * τ ^ (j - 1) :=
                  Rat.mul_nonneg (rat_pow_nonneg (by grind only) _) (rat_pow_nonneg (by grind only) _)
                have hm := rat_mul_le_mul_right hstep_N hfac_nn
                have hlhs : (τ * ((N : Rat) + A)) * (σ ^ i * τ ^ (j - 1)) =
                    ((N : Rat) + A) * σ ^ i * τ ^ j := by
                  rw [hpow_j]; grind only
                have hrhs : (((maskCard S_B : Nat) : Rat) + A) * (σ ^ i * τ ^ (j - 1)) =
                    (((maskCard S_B : Nat) : Rat) + A) * σ ^ i * τ ^ (j - 1) := by grind only
                rw [hlhs, hrhs] at hm
                exact Rat.le_trans hN_bound hm
              cases degree_admissible_loop hσ0 hσ1 hτ0 hτ1 hC1 hA0 hAσ hAτ hmid
                  fuel (maskCard S_B) i (j - 1) hi (by omega) (by omega) hbound_sub (G.induced S_B) with
              | inl hRedSub =>
                left
                exact hasClique_of_hasCliqueIn (hasCliqueIn_of_induced G S_B hRedSub)
              | inr hBlueSub =>
                right
                have hcl_in := hasCliqueIn_compl_induced G S_B hBlueSub
                have hext := hasCliqueIn_extend_pivot (G := G.compl) (S := fun _ => true) (S' := S_B)
                  (fun _ _ => rfl) (v := v) rfl (fun _ hu => hu) hcl_in
                have hj_eq : (j - 1) + 1 = j := by omega
                rw [hj_eq] at hext
                exact hext
            · -- Middle-density case (`graphRedDensity G < σ` and `graphRedDensity G.compl < τ`):
              have hC_le : C ≤ (N : Rat) * σ ^ i * τ ^ j := by
                have hA_le : A * (σ ^ i * τ ^ j) ≤ A := by
                  have hm := rat_mul_le_mul_left (by grind only : σ ^ i * τ ^ j ≤ 1) (by grind only : 0 ≤ A)
                  grind only
                have hdist : ((N : Rat) + A) * σ ^ i * τ ^ j =
                    (N : Rat) * σ ^ i * τ ^ j + A * (σ ^ i * τ ^ j) := by grind only
                rw [hdist] at hN_bound
                grind only
              exact hmid N i j hi2 hj2 hC_le G (by grind only) (by grind only)

/-- **Lemma 4.6 (`lemma_4_6_degree_admissible`, Kim–Liu Section 4.3):**
    If every coloring of $K_N$ with $i, j \ge 2$, $N \ge C \sigma^{-i} \tau^{-j}$,
    red density $< \sigma$, and blue density $< \tau$ contains a red $K_i$ or blue $K_j$,
    then $(\sigma, \tau)$ is admissible. -/
theorem lemma_4_6_degree_admissible {σ τ C : Rat}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hC1 : 1 ≤ C)
    (hmid : ∀ (N i j : Nat), 2 ≤ i → 2 ≤ j →
      C ≤ (N : Rat) * σ ^ i * τ ^ j →
      ∀ G : SimpleGraph N, graphRedDensity G < σ → graphRedDensity G.compl < τ →
        HasClique G i ∨ HasClique G.compl j) :
    AdmissiblePair σ τ := by
  let A := σ / (1 - σ) + τ / (1 - τ)
  have h1mσ_pos : 0 < 1 - σ := by grind only
  have h1mτ_pos : 0 < 1 - τ := by grind only
  have h1mσ_ne : 1 - σ ≠ 0 := by grind only
  have h1mτ_ne : 1 - τ ≠ 0 := by grind only
  have hAσ_pos : 0 < σ / (1 - σ) := rat_div_pos hσ0 h1mσ_pos
  have hAτ_pos : 0 < τ / (1 - τ) := rat_div_pos hτ0 h1mτ_pos
  have hA0 : 0 < A := by dsimp only [A]; grind only
  have hAσ : σ ≤ A * (1 - σ) := by
    dsimp only [A]
    have hcan : (σ / (1 - σ)) * (1 - σ) = σ := rat_div_mul_cancel h1mσ_ne
    have hnn : 0 ≤ (τ / (1 - τ)) * (1 - σ) := Rat.mul_nonneg (by grind only) (by grind only)
    grind only
  have hAτ : τ ≤ A * (1 - τ) := by
    dsimp only [A]
    have hcan : (τ / (1 - τ)) * (1 - τ) = τ := rat_div_mul_cancel h1mτ_ne
    have hnn : 0 ≤ (σ / (1 - σ)) * (1 - τ) := Rat.mul_nonneg (by grind only) (by grind only)
    grind only
  refine ⟨hσ0, hσ1, hτ0, hτ1, C + A, by grind only, ?_⟩
  intro N i j hi hj hN G
  have hextra : 0 ≤ A * (σ ^ i * τ ^ j) :=
    Rat.mul_nonneg (by grind only) (Rat.mul_nonneg (rat_pow_nonneg (by grind only) i) (rat_pow_nonneg (by grind only) j))
  have hN_shift : C + A ≤ ((N : Rat) + A) * σ ^ i * τ ^ j := by grind only
  exact degree_admissible_loop hσ0 hσ1 hτ0 hτ1 hC1 hA0 hAσ hAτ hmid
    (i + j) N i j hi hj (Nat.le_refl _) hN_shift G

/-- **Lemma 4.7 (`lemma_4_7_admissible_2_7_and_3_4`, Kim–Liu Section 4.3):**
    Both $(3/4, 2/7)$ and $(2/7, 3/4)$ are admissible pairs. -/
theorem lemma_4_7_admissible_2_7_and_3_4 :
    AdmissiblePair ((3 : Rat) / 4) ((2 : Rat) / 7) ∧
    AdmissiblePair ((2 : Rat) / 7) ((3 : Rat) / 4) := by
  have hadm_34_27 : AdmissiblePair ((3 : Rat) / 4) ((2 : Rat) / 7) := by
    have hes : AdmissiblePair lem4_7_cert.lam ((641 : Rat) / 1250) := by
      have h := admissible_erdos_szekeres (lam := (609 : Rat) / 1250) (by grind only) (by grind only)
      have heq1 : (1 : Rat) - (609 : Rat) / 1250 = (641 : Rat) / 1250 := by grind only
      rw [heq1] at h
      exact h
    obtain ⟨p', C1_pow, hp'0, hp'1, hC1_ge, hCor43⟩ := corollary_4_3_pair_bound lem4_7_cert hes
    change p' < (5 : Rat) / 7 at hp'1
    have hC1_ge1 : 1 ≤ C1_pow := by
      have h3_ge1 : (1 : Rat) ≤ (3 : Rat) ^ (lem4_7_cert.wn + lem4_7_cert.wd) := by
        have hp := rat_pow_le_pow (by grind only) (by grind only : (1 : Rat) ≤ 3)
          (lem4_7_cert.wn + lem4_7_cert.wd)
        rw [rat_one_pow] at hp; exact hp
      exact Rat.le_trans h3_ge1 hC1_ge
    refine lemma_4_6_degree_admissible (C := C1_pow)
      (by grind only) (by grind only) (by grind only) (by grind only) hC1_ge1 ?_
    intro N i j hi2 hj2 hN_bound G _hred_lt hblue_lt
    have hi1 : 1 ≤ i := by omega
    have hj1 : 1 ≤ j := by omega
    -- `N ≥ 2` since `N ≤ 1` gives `N * (3/4)^i * (2/7)^j < 1 ≤ C1_pow`:
    have hN_ge2 : 2 ≤ N := by
      exact Classical.byContradiction fun hlt2 => by
        have hN_le1 : (N : Rat) ≤ 1 := by exact_mod_cast (by omega : N ≤ 1)
        have hσ_lt1 : ((3 : Rat) / 4) ^ i < 1 := by
          have hp := rat_pow_lt_pow (by grind only) (by grind only : (3 : Rat) / 4 < 1) hi1
          rw [rat_one_pow] at hp; exact hp
        have hτ_le1 : ((2 : Rat) / 7) ^ j ≤ 1 :=
          rat_pow_le_one (by grind only) (by grind only) j
        have hm1 := rat_mul_le_mul hN_le1 (by grind only : ((3 : Rat) / 4) ^ i ≤ ((3 : Rat) / 4) ^ i)
          (by exact_mod_cast Nat.zero_le N) (rat_pow_nonneg (by grind only) i)
        have hm2 := rat_mul_le_mul hm1 hτ_le1
          (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le N) (rat_pow_nonneg (by grind only) i))
          (by grind only)
        grind only
    -- `graphRedDensity G > 1 - 2/7 = 5/7 > p'`:
    have hsum_d := graphRedDensity_add_compl hN_ge2 G
    have hdens_p' : p' ≤ graphRedDensity G := by grind only
    -- Raise `C1_pow ≤ N * (3/4)^i * (2/7)^j` to the 5th power (`wn + wd = 3 + 2 = 5`):
    have hC1_pow5 : C1_pow ≤ C1_pow ^ 5 := by
      have h1 : (1 : Rat) ^ 4 ≤ C1_pow ^ 4 := rat_pow_le_pow (by grind only) hC1_ge1 4
      rw [rat_one_pow] at h1
      have hm := rat_mul_le_mul_left h1 (by grind only : 0 ≤ C1_pow)
      have hp : C1_pow ^ 5 = C1_pow ^ 4 * C1_pow := Rat.pow_succ C1_pow 4
      grind only
    have hp5 := Rat.le_trans hC1_pow5 (rat_pow_le_pow (by grind only) hN_bound 5)
    rw [rat_mul_pow, rat_mul_pow,
        ← rat_pow_mul ((3 : Rat) / 4) i 5, Nat.mul_comm i 5, rat_pow_mul ((3 : Rat) / 4) 5 i,
        ← rat_pow_mul ((2 : Rat) / 7) j 5, Nat.mul_comm j 5, rat_pow_mul ((2 : Rat) / 7) 5 j] at hp5
    -- Check `(3/4)^5 ≤ (609/1250)^2` and `(2/7)^5 ≤ (641/1250)^2 * (387/2000)^3`:
    have hσ_step : ((3 : Rat) / 4) ^ 5 ≤ lem4_7_cert.lam ^ 2 :=
      rat_div_pow_le_of_nat 3 4 5 609 1250 2 (by decide) (by decide) (by decide)
    have hτ_step : ((2 : Rat) / 7) ^ 5 ≤ ((641 : Rat) / 1250) ^ 2 * lem4_7_cert.mu ^ 3 := by
      change ((2 : Rat) / 7) ^ 5 ≤ ((641 : Rat) / 1250) ^ 2 * ((387 : Rat) / 2000) ^ 3
      rw [rat_div_pow 2 7 (by grind only) 5,
          rat_div_pow 641 1250 (by grind only) 2,
          rat_div_pow 387 2000 (by grind only) 3]
      have hrhs : ((641 : Rat) ^ 2 / (1250 : Rat) ^ 2) * ((387 : Rat) ^ 3 / (2000 : Rat) ^ 3) =
          ((641 ^ 2 * 387 ^ 3 : Nat) : Rat) / ((1250 ^ 2 * 2000 ^ 3 : Nat) : Rat) := by
        have hc1 : ((641 ^ 2 * 387 ^ 3 : Nat) : Rat) = (641 : Rat) ^ 2 * (387 : Rat) ^ 3 := by exact_mod_cast rfl
        have hc2 : ((1250 ^ 2 * 2000 ^ 3 : Nat) : Rat) = (1250 : Rat) ^ 2 * (2000 : Rat) ^ 3 := by exact_mod_cast rfl
        rw [hc1, hc2]; grind only
      have hlhs : (2 : Rat) ^ 5 / (7 : Rat) ^ 5 = ((2 ^ 5 : Nat) : Rat) / ((7 ^ 5 : Nat) : Rat) := by
        have hc1 : ((2 ^ 5 : Nat) : Rat) = (2 : Rat) ^ 5 := by exact_mod_cast rfl
        have hc2 : ((7 ^ 5 : Nat) : Rat) = (7 : Rat) ^ 5 := by exact_mod_cast rfl
        rw [hc1, hc2]
      rw [hlhs, hrhs]
      have hd1_pos : (0 : Rat) < ((7 ^ 5 : Nat) : Rat) := by exact_mod_cast (by decide : 0 < 7 ^ 5)
      have hd2_pos : (0 : Rat) < ((1250 ^ 2 * 2000 ^ 3 : Nat) : Rat) := by
        exact_mod_cast (by decide : 0 < 1250 ^ 2 * 2000 ^ 3)
      rw [rat_div_le_iff hd1_pos]
      apply rat_le_of_mul_le_mul_right hd2_pos
      have hd2_ne : ((1250 ^ 2 * 2000 ^ 3 : Nat) : Rat) ≠ 0 := by grind only
      have hcan := rat_div_mul_cancel (a := ((641 ^ 2 * 387 ^ 3 : Nat) : Rat)) hd2_ne
      have hassoc : ((((641 ^ 2 * 387 ^ 3 : Nat) : Rat) / ((1250 ^ 2 * 2000 ^ 3 : Nat) : Rat)) *
          ((7 ^ 5 : Nat) : Rat)) * ((1250 ^ 2 * 2000 ^ 3 : Nat) : Rat) =
          ((641 ^ 2 * 387 ^ 3 * 7 ^ 5 : Nat) : Rat) := by
        have hc : ((641 ^ 2 * 387 ^ 3 * 7 ^ 5 : Nat) : Rat) =
            ((641 ^ 2 * 387 ^ 3 : Nat) : Rat) * ((7 ^ 5 : Nat) : Rat) := by exact_mod_cast rfl
        rw [hc]; grind only
      rw [hassoc]
      have hlhs_cast : ((2 ^ 5 : Nat) : Rat) * ((1250 ^ 2 * 2000 ^ 3 : Nat) : Rat) =
          ((2 ^ 5 * (1250 ^ 2 * 2000 ^ 3) : Nat) : Rat) := by exact_mod_cast rfl
      rw [hlhs_cast]
      exact_mod_cast (by decide : 2 ^ 5 * (1250 ^ 2 * 2000 ^ 3) ≤ 641 ^ 2 * 387 ^ 3 * 7 ^ 5)
    have hσ_i : (((3 : Rat) / 4) ^ 5) ^ i ≤ lem4_7_cert.lam ^ (2 * i) := by
      rw [rat_pow_mul lem4_7_cert.lam 2 i]
      exact rat_pow_le_pow (rat_pow_nonneg (by grind only) 5) hσ_step i
    have hτ_j : (((2 : Rat) / 7) ^ 5) ^ j ≤ (((641 : Rat) / 1250) ^ 2 * lem4_7_cert.mu ^ 3) ^ j :=
      rat_pow_le_pow (rat_pow_nonneg (by grind only) 5) hτ_step j
    have hN5_nn : (0 : Rat) ≤ (N : Rat) ^ 5 := rat_pow_nonneg (by exact_mod_cast Nat.zero_le N) 5
    have hcor_bound : C1_pow ≤
        (N : Rat) ^ (lem4_7_cert.wn + lem4_7_cert.wd) *
          lem4_7_cert.lam ^ (lem4_7_cert.wd * i) *
          (((641 : Rat) / 1250) ^ lem4_7_cert.wd * lem4_7_cert.mu ^ lem4_7_cert.wn) ^ j := by
      change C1_pow ≤ (N : Rat) ^ 5 * lem4_7_cert.lam ^ (2 * i) *
        (((641 : Rat) / 1250) ^ 2 * lem4_7_cert.mu ^ 3) ^ j
      have hm1 := rat_mul_le_mul_left hσ_i hN5_nn
      have hm2 := rat_mul_le_mul hm1 hτ_j
        (Rat.mul_nonneg hN5_nn (rat_pow_nonneg (rat_pow_nonneg (by grind only) 5) i))
        (rat_pow_nonneg
          (Rat.mul_nonneg (rat_pow_nonneg (by grind only) 2)
            (rat_pow_nonneg (by have := lem4_7_cert.h_param.2.2.1; grind only) 3)) j)
      exact Rat.le_trans hp5 hm2
    exact hCor43 N i j hi1 hj1 hcor_bound G hdens_p'
  exact ⟨hadm_34_27, admissible_symm hadm_34_27⟩

/-- **Theorem 1.1 (`kim_liu_theorem_1_1_ramsey_3_546`, Kim–Liu Main Two-Color Theorem):**
    For every sufficiently large integer $k$, $R(k, k) \le 3.546^k$ (`1773 / 500 = 3.546`). -/
theorem kim_liu_theorem_1_1_ramsey_3_546 :
    ∃ K₀ : Nat, 1 ≤ K₀ ∧
      ∀ (k N : Nat), K₀ ≤ k →
        500 ^ k * N ≥ 1773 ^ k →
        ∀ G : SimpleGraph N, HasClique G k ∨ HasClique G.compl k := by
  have hadm : AdmissiblePair thm1_1_cert.lam ((3 : Rat) / 4) :=
    lemma_4_7_admissible_2_7_and_3_4.2
  refine diagonal_bound_of_cert thm1_1_cert rfl hadm (num := 1773) (den := 500)
    (by decide) (by decide) ?_
  change (1 : Rat) < (((1773 : Rat) / 500) ^ 17) *
    (((2 : Rat) / 7) ^ 11 * (((3 : Rat) / 4) ^ 11 * ((7 : Rat) / 15) ^ 6))
  rw [rat_div_pow 1773 500 (by grind only) 17,
      rat_div_pow 2 7 (by grind only) 11,
      rat_div_pow 3 4 (by grind only) 11,
      rat_div_pow 7 15 (by grind only) 6]
  have hnum : ((1773 : Rat) ^ 17 / (500 : Rat) ^ 17) *
      (((2 : Rat) ^ 11 / (7 : Rat) ^ 11) * (((3 : Rat) ^ 11 / (4 : Rat) ^ 11) * ((7 : Rat) ^ 6 / (15 : Rat) ^ 6))) =
      ((1773 ^ 17 * 2 ^ 11 * 3 ^ 11 * 7 ^ 6 : Nat) : Rat) /
        ((500 ^ 17 * 7 ^ 11 * 4 ^ 11 * 15 ^ 6 : Nat) : Rat) := by
    have hc1 : ((1773 ^ 17 * 2 ^ 11 * 3 ^ 11 * 7 ^ 6 : Nat) : Rat) =
        (1773 : Rat) ^ 17 * (2 : Rat) ^ 11 * (3 : Rat) ^ 11 * (7 : Rat) ^ 6 := by exact_mod_cast rfl
    have hc2 : ((500 ^ 17 * 7 ^ 11 * 4 ^ 11 * 15 ^ 6 : Nat) : Rat) =
        (500 : Rat) ^ 17 * (7 : Rat) ^ 11 * (4 : Rat) ^ 11 * (15 : Rat) ^ 6 := by exact_mod_cast rfl
    rw [hc1, hc2]; grind only
  rw [hnum]
  have hden_pos : (0 : Rat) < ((500 ^ 17 * 7 ^ 11 * 4 ^ 11 * 15 ^ 6 : Nat) : Rat) := by
    exact_mod_cast (by decide : 0 < 500 ^ 17 * 7 ^ 11 * 4 ^ 11 * 15 ^ 6)
  rw [rat_lt_div_iff hden_pos, Rat.one_mul]
  exact_mod_cast (by decide : 500 ^ 17 * 7 ^ 11 * 4 ^ 11 * 15 ^ 6 < 1773 ^ 17 * 2 ^ 11 * 3 ^ 11 * 7 ^ 6)

end KimLiuRamsey
