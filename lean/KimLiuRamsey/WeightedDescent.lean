import KimLiuRamsey.MulticolorBounds
import KimLiuRamsey.DescentCerts

/-!
# KimLiuRamsey.WeightedDescent

Pure-kernel (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms)
formalization of:
1. **Sharpened Multicolor Theorem 1.2 Bounds** via globally optimized rational `KappaCert` chains:
   - `improved_three_colors_24_13`: $R_3(k) \le 24.13^k$ (`2413 / 100`, improving $24.24^k$),
   - `improved_four_colors_248_50`: $R_4(k) \le 248.50^k$ (`497 / 2`, improving $249.23^k$).
2. **Maximum-Degree Admissibility Recursion (`lemma_4_6_max_deg_admissible`) & Coin-Flip
   Second-Moment Retained-Set Cut Lemma (`retained_set_cut_exists`):**
   Constructs disjoint page and candidate sets `(X_0, Y)` with $|X_0| \ge N/4$, $|Y| \ge N/3$, and
   uniform minimum red degree $\ge (p_0 - \varepsilon)|Y|$ from every vertex of $X_0$ into $Y$.
3. **Multi-Stage Retained-Set Weighted Blue Descent (`kim_liu_section_8_ramsey_3_499`):**
   Carries out and kernel-verifies the retained-set weighted blue descent sketched without proof in
   Section 8 (lines 978–980) of Jaehoon Kim and Hong Liu (`arXiv:2612.22375`, Dec 14, 2026), proving
   $$R(k, k) \le 3.499^k \qquad (\text{for all sufficiently large } k).$$
-/

namespace KimLiuRamsey

set_option exponentiation.threshold 16384

private theorem wd_dite_true {α : Sort _} {p : Prop} [Decidable p] (hp : p)
    {a : p → α} {b : ¬ p → α} :
    (if h : p then a h else b h) = a hp := by simp [hp]

private theorem wd_dite_false {α : Sort _} {p : Prop} [Decidable p] (hnp : ¬ p)
    {a : p → α} {b : ¬ p → α} :
    (if h : p then a h else b h) = b hnp := by simp [hnp]

private theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  exact_mod_cast Nat.zero_le n

private theorem rat_le_div_add_one_mul {X D : Rat} (hD : 0 < D) : X ≤ (X / D + 1) * D := by
  have hc := rat_div_mul_cancel (a := X) (by grind only : D ≠ 0)
  grind only

/-! ## Section 1: Log-Free Barycentric Cone Interpolation, Max-Degree Lemma 4.6 & `Nat` Bridges -/

private theorem rat_mul_comm_two (a b : Rat) : a * b = b * a := by grind only
private theorem rat_mul_four_swap (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by grind only
private theorem rat_mul_three_assoc (a b c : Rat) : a * (b * c) = a * b * c := by grind only
private theorem rat_mul_four_assoc (a b c d : Rat) : a * (b * c * d) = a * b * c * d := by grind only
private theorem rat_mul_three_swap23 (a b c : Rat) : a * b * c = a * c * b := by grind only

private theorem rat_alg_finish (n1 n2 l q m v a t m24 : Rat) :
    ((n1 * n2) * (l * ((q * m) * v))) * (a * t * m24) =
      ((a * n1) * q) * (t * n2) * (m24 * m) * (l * v) := by grind only

private theorem rat_alg_five_group (a b c d e : Rat) :
    (a * b * c) * (d * e) = (a * b * d * c) * e := by grind only

private theorem rat_alg_step (n1 l q rj a b24 : Rat) :
    (n1 * (l * (q * rj))) * (a * b24) = ((a * n1) * q) * (b24 * rj) * l := by grind only

private theorem rat_alg_lnext (a n qp qj q24 : Rat) :
    (a * n * qp) * (qj * q24) = (a * q24) * n * (qp * qj) := by grind only

/-- Per-vertex degree partition: `deg_R(v) + deg_B(v) = N - 1` for every vertex `v` when `1 ≤ N`. -/
theorem vertex_red_add_blue_deg {N : Nat} (hN : 1 ≤ N) (G : SimpleGraph N) (v : Fin N) :
    maskCard (fun u => G.adj v u) + maskCard (fun u => G.compl.adj v u) = N - 1 := by
  have htot :
      maskCard (fun u => G.adj v u) + maskCard (fun u => G.compl.adj v u) +
        sumFinNat N (fun u => if u = v then 1 else 0) = N := by
    unfold maskCard
    rw [← sumFinNat_add, ← sumFinNat_add]
    have h1 :
        (fun u : Fin N =>
          (if G.adj v u = true then 1 else 0) +
          (if G.compl.adj v u = true then 1 else 0) +
          (if u = v then 1 else 0)) = fun _ => 1 := by
      funext u
      by_cases huv : u = v
      · subst huv
        simp [G.loopless u, G.compl.loopless u]
      · have hvu : v ≠ u := fun h => huv h.symm
        have hcadj : G.compl.adj v u = !G.adj v u := by
          unfold SimpleGraph.compl; dsimp only; simp [hvu]
        rw [hcadj]
        simp only [huv, ↓reduceIte, Nat.add_zero]
        cases G.adj v u <;> rfl
    rw [h1, sumFinNat_const, Nat.mul_one]
  rw [sumFinNat_single] at htot
  omega

/-- Inductive step of maximum-degree Lemma 4.6 on `i + j ≤ fuel` with additive shift `A`. -/
theorem max_deg_admissible_loop {σ τ C A : Rat}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hC1 : 1 ≤ C) (hA0 : 0 < A)
    (hAσ : σ ≤ A * (1 - σ)) (hAτ : τ ≤ A * (1 - τ))
    (hmid : ∀ (N i j : Nat), 2 ≤ i → 2 ≤ j →
      C ≤ (N : Rat) * σ ^ i * τ ^ j →
      ∀ G : SimpleGraph N,
        (∀ v : Fin N, ((maskCard (fun u => G.adj v u) : Nat) : Rat) < σ * (((N - 1 : Nat) : Rat))) →
        (∀ v : Fin N, ((maskCard (fun u => G.compl.adj v u) : Nat) : Rat) < τ * (((N - 1 : Nat) : Rat))) →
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
          by_cases hred_v : ∃ v : Fin N,
              σ * (((N - 1 : Nat) : Rat)) ≤ ((maskCard (fun u => G.adj v u) : Nat) : Rat)
          · obtain ⟨v, hv_deg⟩ := hred_v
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
            cases max_deg_admissible_loop hσ0 hσ1 hτ0 hτ1 hC1 hA0 hAσ hAτ hmid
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
          · by_cases hblue_v : ∃ v : Fin N,
                τ * (((N - 1 : Nat) : Rat)) ≤ ((maskCard (fun u => G.compl.adj v u) : Nat) : Rat)
            · obtain ⟨v, hv_deg⟩ := hblue_v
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
              cases max_deg_admissible_loop hσ0 hσ1 hτ0 hτ1 hC1 hA0 hAσ hAτ hmid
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
            · have hC_le : C ≤ (N : Rat) * σ ^ i * τ ^ j := by
                have hA_le : A * (σ ^ i * τ ^ j) ≤ A := by
                  have hm := rat_mul_le_mul_left (by grind only : σ ^ i * τ ^ j ≤ 1) (by grind only : 0 ≤ A)
                  grind only
                have hdist : ((N : Rat) + A) * σ ^ i * τ ^ j =
                    (N : Rat) * σ ^ i * τ ^ j + A * (σ ^ i * τ ^ j) := by grind only
                rw [hdist] at hN_bound
                grind only
              have hall_red : ∀ v : Fin N,
                  ((maskCard (fun u => G.adj v u) : Nat) : Rat) < σ * (((N - 1 : Nat) : Rat)) :=
                fun v => Classical.byContradiction fun hge => hred_v ⟨v, by grind only⟩
              have hall_blue : ∀ v : Fin N,
                  ((maskCard (fun u => G.compl.adj v u) : Nat) : Rat) < τ * (((N - 1 : Nat) : Rat)) :=
                fun v => Classical.byContradiction fun hge => hblue_v ⟨v, by grind only⟩
              exact hmid N i j hi2 hj2 hC_le G hall_red hall_blue

theorem lemma_4_6_max_deg_admissible {σ τ C : Rat}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hC1 : 1 ≤ C)
    (hmid : ∀ (N i j : Nat), 2 ≤ i → 2 ≤ j →
      C ≤ (N : Rat) * σ ^ i * τ ^ j →
      ∀ G : SimpleGraph N,
        (∀ v : Fin N, ((maskCard (fun u => G.adj v u) : Nat) : Rat) < σ * (((N - 1 : Nat) : Rat))) →
        (∀ v : Fin N, ((maskCard (fun u => G.compl.adj v u) : Nat) : Rat) < τ * (((N - 1 : Nat) : Rat))) →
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
  exact max_deg_admissible_loop hσ0 hσ1 hτ0 hτ1 hC1 hA0 hAσ hAτ hmid
    (i + j) N i j hi hj (Nat.le_refl _) hN_shift G

theorem rat_pow_cone_interp {X Y : Rat} (hX : 0 < X) (hY : 0 < Y)
    {an ad bn bd : Nat} (hΔ : an * bd < bn * ad)
    (ha : 1 ≤ X ^ an * Y ^ ad) (hb : 1 ≤ X ^ bn * Y ^ bd)
    {i j : Nat} (hlo : an * j ≤ ad * i) (hhi : bd * i ≤ bn * j) :
    1 ≤ X ^ i * Y ^ j := by
  let α := ad * i - an * j
  let β := bn * j - bd * i
  let Δ := bn * ad - an * bd
  have hΔ1 : 1 ≤ Δ := by omega
  have hα_add : α + an * j = ad * i := Nat.sub_add_cancel hlo
  have hβ_add : β + bd * i = bn * j := Nat.sub_add_cancel hhi
  have hΔ_add : Δ + an * bd = bn * ad := Nat.sub_add_cancel (Nat.le_of_lt hΔ)
  have hα_i : (α : Int) + (an : Int) * (j : Int) = (ad : Int) * (i : Int) := by exact_mod_cast hα_add
  have hβ_i : (β : Int) + (bd : Int) * (i : Int) = (bn : Int) * (j : Int) := by exact_mod_cast hβ_add
  have hΔ_i : (Δ : Int) + (an : Int) * (bd : Int) = (bn : Int) * (ad : Int) := by exact_mod_cast hΔ_add
  have hi_i : (an : Int) * (β : Int) + (bn : Int) * (α : Int) = (Δ : Int) * (i : Int) := by grind only
  have hj_i : (ad : Int) * (β : Int) + (bd : Int) * (α : Int) = (Δ : Int) * (j : Int) := by grind only
  have hi_n : an * β + bn * α = Δ * i := by exact_mod_cast hi_i
  have hj_n : ad * β + bd * α = Δ * j := by exact_mod_cast hj_i
  have hX_nn : 0 ≤ X := by grind only
  have hY_nn : 0 ≤ Y := by grind only
  have hpow_eq : (X ^ i * Y ^ j) ^ Δ = (X ^ an * Y ^ ad) ^ β * (X ^ bn * Y ^ bd) ^ α := by
    rw [rat_mul_pow (X ^ i) (Y ^ j) Δ,
        ← rat_pow_mul X i Δ, Nat.mul_comm i Δ, ← hi_n, rat_pow_add X (an * β) (bn * α),
        rat_pow_mul X an β, rat_pow_mul X bn α,
        ← rat_pow_mul Y j Δ, Nat.mul_comm j Δ, ← hj_n, rat_pow_add Y (ad * β) (bd * α),
        rat_pow_mul Y ad β, rat_pow_mul Y bd α,
        rat_mul_pow (X ^ an) (Y ^ ad) β,
        rat_mul_pow (X ^ bn) (Y ^ bd) α]
    exact rat_mul_four_swap _ _ _ _
  have h1 : (1 : Rat) ^ β ≤ (X ^ an * Y ^ ad) ^ β := rat_pow_le_pow (by grind only) ha β
  have h2 : (1 : Rat) ^ α ≤ (X ^ bn * Y ^ bd) ^ α := rat_pow_le_pow (by grind only) hb α
  rw [rat_one_pow] at h1 h2
  have hm := rat_mul_le_mul h1 h2 (by grind only)
    (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg hX_nn bn) (rat_pow_nonneg hY_nn bd)) α)
  rw [← hpow_eq, Rat.one_mul] at hm
  have h1Δ : (1 : Rat) ^ Δ ≤ (X ^ i * Y ^ j) ^ Δ := by rw [rat_one_pow]; exact hm
  exact rat_le_of_pow_le_pow (by grind only)
    (Rat.mul_nonneg (rat_pow_nonneg hX_nn i) (rat_pow_nonneg hY_nn j)) hΔ1 h1Δ

theorem rat_pow_cone_le {A B C D : Rat}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    {an ad bn bd : Nat} (hΔ : an * bd < bn * ad)
    (ha : A ^ an * B ^ ad ≤ C ^ an * D ^ ad)
    (hb : A ^ bn * B ^ bd ≤ C ^ bn * D ^ bd)
    {i j : Nat} (hlo : an * j ≤ ad * i) (hhi : bd * i ≤ bn * j) :
    A ^ i * B ^ j ≤ C ^ i * D ^ j := by
  let X := C / A
  let Y := D / B
  have hX : 0 < X := rat_div_pos hC hA
  have hY : 0 < Y := rat_div_pos hD hB
  have hA_ne : A ≠ 0 := by grind only
  have hB_ne : B ≠ 0 := by grind only
  have hdiv_eq : ∀ (p q : Nat), X ^ p * Y ^ q = (C ^ p * D ^ q) / (A ^ p * B ^ q) := by
    intro p q
    dsimp only [X, Y]
    rw [rat_div_pow C A hA_ne p, rat_div_pow D B hB_ne q]
    have hAp_ne : A ^ p ≠ 0 := rat_pow_ne_zero hA_ne p
    have hBq_ne : B ^ q ≠ 0 := rat_pow_ne_zero hB_ne q
    grind only
  have ha1 : 1 ≤ X ^ an * Y ^ ad := by
    rw [hdiv_eq an ad, rat_le_div_iff (Rat.mul_pos (rat_pow_pos hA an) (rat_pow_pos hB ad)), Rat.one_mul]
    exact ha
  have hb1 : 1 ≤ X ^ bn * Y ^ bd := by
    rw [hdiv_eq bn bd, rat_le_div_iff (Rat.mul_pos (rat_pow_pos hA bn) (rat_pow_pos hB bd)), Rat.one_mul]
    exact hb
  have hij := rat_pow_cone_interp hX hY hΔ ha1 hb1 hlo hhi
  rw [hdiv_eq i j, rat_le_div_iff (Rat.mul_pos (rat_pow_pos hA i) (rat_pow_pos hB j)), Rat.one_mul] at hij
  exact hij

theorem rat_pow_ray_ge_int {A B C D : Rat}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    {m : Nat} (hAC : A ≤ C) (hm0 : A ^ m * B ≤ C ^ m * D)
    {i j : Nat} (hlo : m * j ≤ i) :
    A ^ i * B ^ j ≤ C ^ i * D ^ j := by
  let α := i - m * j
  have hα : α + m * j = i := Nat.sub_add_cancel hlo
  have hA_nn : 0 ≤ A := by grind only
  have hB_nn : 0 ≤ B := by grind only
  have hC_nn : 0 ≤ C := by grind only
  have hD_nn : 0 ≤ D := by grind only
  have h1 : A ^ α ≤ C ^ α := rat_pow_le_pow hA_nn hAC α
  have h2 : (A ^ m * B) ^ j ≤ (C ^ m * D) ^ j :=
    rat_pow_le_pow (Rat.mul_nonneg (rat_pow_nonneg hA_nn m) hB_nn) hm0 j
  have hm := rat_mul_le_mul h1 h2 (rat_pow_nonneg hA_nn α)
    (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg hC_nn m) hD_nn) j)
  have hlhs : A ^ α * (A ^ m * B) ^ j = A ^ i * B ^ j := by
    rw [rat_mul_pow (A ^ m) B j, ← rat_pow_mul A m j, rat_mul_three_assoc (A ^ α) (A ^ (m * j)) (B ^ j),
        ← rat_pow_add A α (m * j), hα]
  have hrhs : C ^ α * (C ^ m * D) ^ j = C ^ i * D ^ j := by
    rw [rat_mul_pow (C ^ m) D j, ← rat_pow_mul C m j, rat_mul_three_assoc (C ^ α) (C ^ (m * j)) (D ^ j),
        ← rat_pow_add C α (m * j), hα]
  rw [hlhs, hrhs] at hm
  exact hm

theorem rat_div_pow_le_mul_pow_of_nat
    (rn rd eR a1 b1 e1 a2 b2 e2 eP : Nat)
    (hrd : 0 < rd) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hnat : rn ^ eR * ((b1 ^ e1 * b2 ^ e2) ^ eP) ≤ rd ^ eR * ((a1 ^ e1 * a2 ^ e2) ^ eP)) :
    ((rn : Rat) / (rd : Rat)) ^ eR ≤
      (((a1 : Rat) / (b1 : Rat)) ^ e1 * ((a2 : Rat) / (b2 : Rat)) ^ e2) ^ eP := by
  have hrd_r : (0 : Rat) < (rd : Rat) := by exact_mod_cast hrd
  have hb1_r : (0 : Rat) < (b1 : Rat) := by exact_mod_cast hb1
  have hb2_r : (0 : Rat) < (b2 : Rat) := by exact_mod_cast hb2
  rw [rat_div_pow (rn : Rat) (rd : Rat) (by grind only) eR,
      rat_div_pow (a1 : Rat) (b1 : Rat) (by grind only) e1,
      rat_div_pow (a2 : Rat) (b2 : Rat) (by grind only) e2]
  have hdL : (0 : Rat) < (rd : Rat) ^ eR := rat_pow_pos hrd_r eR
  have hdR_base : (0 : Rat) < (b1 : Rat) ^ e1 * (b2 : Rat) ^ e2 :=
    Rat.mul_pos (rat_pow_pos hb1_r e1) (rat_pow_pos hb2_r e2)
  have hdR : (0 : Rat) < ((b1 : Rat) ^ e1 * (b2 : Rat) ^ e2) ^ eP := rat_pow_pos hdR_base eP
  have hdiv_mul : ((a1 : Rat) ^ e1 / (b1 : Rat) ^ e1) * ((a2 : Rat) ^ e2 / (b2 : Rat) ^ e2) =
      ((a1 : Rat) ^ e1 * (a2 : Rat) ^ e2) / ((b1 : Rat) ^ e1 * (b2 : Rat) ^ e2) := by
    have hb1_ne : (b1 : Rat) ^ e1 ≠ 0 := rat_pow_ne_zero (by grind only) e1
    have hb2_ne : (b2 : Rat) ^ e2 ≠ 0 := rat_pow_ne_zero (by grind only) e2
    grind only
  rw [hdiv_mul, rat_div_pow ((a1 : Rat) ^ e1 * (a2 : Rat) ^ e2) ((b1 : Rat) ^ e1 * (b2 : Rat) ^ e2)
      (rat_ne_zero_of_pos hdR_base) eP]
  apply rat_le_of_mul_le_mul_right hdL
  apply rat_le_of_mul_le_mul_right hdR
  have hdL_ne : (rd : Rat) ^ eR ≠ 0 := rat_ne_zero_of_pos hdL
  have hdR_ne : ((b1 : Rat) ^ e1 * (b2 : Rat) ^ e2) ^ eP ≠ 0 := rat_ne_zero_of_pos hdR
  have hlhs : (((rn : Rat) ^ eR / (rd : Rat) ^ eR) * (rd : Rat) ^ eR) *
      ((b1 : Rat) ^ e1 * (b2 : Rat) ^ e2) ^ eP =
      (rn : Rat) ^ eR * ((b1 : Rat) ^ e1 * (b2 : Rat) ^ e2) ^ eP := by
    rw [rat_div_mul_cancel hdL_ne]
  have hrhs : (((((a1 : Rat) ^ e1 * (a2 : Rat) ^ e2) ^ eP) / (((b1 : Rat) ^ e1 * (b2 : Rat) ^ e2) ^ eP)) *
      (rd : Rat) ^ eR) * (((b1 : Rat) ^ e1 * (b2 : Rat) ^ e2) ^ eP) =
      (rd : Rat) ^ eR * (((a1 : Rat) ^ e1 * (a2 : Rat) ^ e2) ^ eP) := by
    have hc := rat_div_mul_cancel (a := ((a1 : Rat) ^ e1 * (a2 : Rat) ^ e2) ^ eP) hdR_ne
    grind only
  rw [hlhs, hrhs]
  have hcast : ((rn ^ eR * ((b1 ^ e1 * b2 ^ e2) ^ eP) : Nat) : Rat) ≤
      ((rd ^ eR * ((a1 ^ e1 * a2 ^ e2) ^ eP) : Nat) : Rat) := by exact_mod_cast hnat
  have hc1 : ((rn ^ eR * ((b1 ^ e1 * b2 ^ e2) ^ eP) : Nat) : Rat) =
      (rn : Rat) ^ eR * ((b1 : Rat) ^ e1 * (b2 : Rat) ^ e2) ^ eP := by exact_mod_cast rfl
  have hc2 : ((rd ^ eR * ((a1 ^ e1 * a2 ^ e2) ^ eP) : Nat) : Rat) =
      (rd : Rat) ^ eR * ((a1 : Rat) ^ e1 * (a2 : Rat) ^ e2) ^ eP := by exact_mod_cast rfl
  rw [hc1, hc2] at hcast
  exact hcast

theorem rat_two_pow_le_two_pow_of_nat
    (sn sd e1 tn td e2 ln ld e3 mn md e4 : Nat)
    (hsd : 0 < sd) (htd : 0 < td) (hld : 0 < ld) (hmd : 0 < md)
    (hnat : (sn ^ e1 * tn ^ e2) * (ld ^ e3 * md ^ e4) ≤
            (ln ^ e3 * mn ^ e4) * (sd ^ e1 * td ^ e2)) :
    ((sn : Rat) / (sd : Rat)) ^ e1 * ((tn : Rat) / (td : Rat)) ^ e2 ≤
      ((ln : Rat) / (ld : Rat)) ^ e3 * ((mn : Rat) / (md : Rat)) ^ e4 := by
  have hsd_r : (0 : Rat) < (sd : Rat) := by exact_mod_cast hsd
  have htd_r : (0 : Rat) < (td : Rat) := by exact_mod_cast htd
  have hld_r : (0 : Rat) < (ld : Rat) := by exact_mod_cast hld
  have hmd_r : (0 : Rat) < (md : Rat) := by exact_mod_cast hmd
  rw [rat_div_pow (sn : Rat) (sd : Rat) (by grind only) e1,
      rat_div_pow (tn : Rat) (td : Rat) (by grind only) e2,
      rat_div_pow (ln : Rat) (ld : Rat) (by grind only) e3,
      rat_div_pow (mn : Rat) (md : Rat) (by grind only) e4]
  have hdL : (0 : Rat) < (sd : Rat) ^ e1 * (td : Rat) ^ e2 :=
    Rat.mul_pos (rat_pow_pos hsd_r e1) (rat_pow_pos htd_r e2)
  have hdR : (0 : Rat) < (ld : Rat) ^ e3 * (md : Rat) ^ e4 :=
    Rat.mul_pos (rat_pow_pos hld_r e3) (rat_pow_pos hmd_r e4)
  apply rat_le_of_mul_le_mul_right hdL
  apply rat_le_of_mul_le_mul_right hdR
  have hs_ne : (sd : Rat) ^ e1 ≠ 0 := rat_pow_ne_zero (by grind only) e1
  have ht_ne : (td : Rat) ^ e2 ≠ 0 := rat_pow_ne_zero (by grind only) e2
  have hl_ne : (ld : Rat) ^ e3 ≠ 0 := rat_pow_ne_zero (by grind only) e3
  have hm_ne : (md : Rat) ^ e4 ≠ 0 := rat_pow_ne_zero (by grind only) e4
  have hlhs : ((((sn : Rat) ^ e1 / (sd : Rat) ^ e1) * ((tn : Rat) ^ e2 / (td : Rat) ^ e2)) *
      ((sd : Rat) ^ e1 * (td : Rat) ^ e2)) * ((ld : Rat) ^ e3 * (md : Rat) ^ e4) =
      ((sn : Rat) ^ e1 * (tn : Rat) ^ e2) * ((ld : Rat) ^ e3 * (md : Rat) ^ e4) := by grind only
  have hrhs : ((((ln : Rat) ^ e3 / (ld : Rat) ^ e3) * ((mn : Rat) ^ e4 / (md : Rat) ^ e4)) *
      ((sd : Rat) ^ e1 * (td : Rat) ^ e2)) * ((ld : Rat) ^ e3 * (md : Rat) ^ e4) =
      ((ln : Rat) ^ e3 * (mn : Rat) ^ e4) * ((sd : Rat) ^ e1 * (td : Rat) ^ e2) := by grind only
  rw [hlhs, hrhs]
  have hcast : (((sn ^ e1 * tn ^ e2) * (ld ^ e3 * md ^ e4) : Nat) : Rat) ≤
      (((ln ^ e3 * mn ^ e4) * (sd ^ e1 * td ^ e2) : Nat) : Rat) := by exact_mod_cast hnat
  have hc1 : (((sn ^ e1 * tn ^ e2) * (ld ^ e3 * md ^ e4) : Nat) : Rat) =
      ((sn : Rat) ^ e1 * (tn : Rat) ^ e2) * ((ld : Rat) ^ e3 * (md : Rat) ^ e4) := by exact_mod_cast rfl
  have hc2 : (((ln ^ e3 * mn ^ e4) * (sd ^ e1 * td ^ e2) : Nat) : Rat) =
      ((ln : Rat) ^ e3 * (mn : Rat) ^ e4) * ((sd : Rat) ^ e1 * (td : Rat) ^ e2) := by exact_mod_cast rfl
  rw [hc1, hc2] at hcast
  exact hcast

private theorem rat_pow25_swap23 (a b c : Rat) :
    (a ^ 25 * b ^ 25) * c ^ 25 = (a * c * b) ^ 25 := by
  rw [rat_mul_pow (a * c) b 25, rat_mul_pow a c 25]
  exact rat_mul_three_swap23 (a ^ 25) (b ^ 25) (c ^ 25)

theorem rat_one_pow_le_two_pow_of_nat
    (sn sd e1 ln ld e3 mn md e4 : Nat)
    (hsd : 0 < sd) (hld : 0 < ld) (hmd : 0 < md)
    (hnat : sn ^ e1 * (ld ^ e3 * md ^ e4) ≤ (ln ^ e3 * mn ^ e4) * sd ^ e1) :
    ((sn : Rat) / (sd : Rat)) ^ e1 ≤
      ((ln : Rat) / (ld : Rat)) ^ e3 * ((mn : Rat) / (md : Rat)) ^ e4 := by
  have hsd_r : (0 : Rat) < (sd : Rat) := by exact_mod_cast hsd
  have hld_r : (0 : Rat) < (ld : Rat) := by exact_mod_cast hld
  have hmd_r : (0 : Rat) < (md : Rat) := by exact_mod_cast hmd
  rw [rat_div_pow (sn : Rat) (sd : Rat) (by grind only) e1,
      rat_div_pow (ln : Rat) (ld : Rat) (by grind only) e3,
      rat_div_pow (mn : Rat) (md : Rat) (by grind only) e4]
  have hdL : (0 : Rat) < (sd : Rat) ^ e1 := rat_pow_pos hsd_r e1
  have hdR : (0 : Rat) < (ld : Rat) ^ e3 * (md : Rat) ^ e4 :=
    Rat.mul_pos (rat_pow_pos hld_r e3) (rat_pow_pos hmd_r e4)
  apply rat_le_of_mul_le_mul_right hdL
  apply rat_le_of_mul_le_mul_right hdR
  have hs_ne : (sd : Rat) ^ e1 ≠ 0 := rat_pow_ne_zero (by grind only) e1
  have hl_ne : (ld : Rat) ^ e3 ≠ 0 := rat_pow_ne_zero (by grind only) e3
  have hm_ne : (md : Rat) ^ e4 ≠ 0 := rat_pow_ne_zero (by grind only) e4
  have hlhs : (((sn : Rat) ^ e1 / (sd : Rat) ^ e1) * (sd : Rat) ^ e1) * ((ld : Rat) ^ e3 * (md : Rat) ^ e4) =
      (sn : Rat) ^ e1 * ((ld : Rat) ^ e3 * (md : Rat) ^ e4) := by grind only
  have hrhs : ((((ln : Rat) ^ e3 / (ld : Rat) ^ e3) * ((mn : Rat) ^ e4 / (md : Rat) ^ e4)) *
      (sd : Rat) ^ e1) * ((ld : Rat) ^ e3 * (md : Rat) ^ e4) =
      ((ln : Rat) ^ e3 * (mn : Rat) ^ e4) * (sd : Rat) ^ e1 := by grind only
  rw [hlhs, hrhs]
  have hcast : ((sn ^ e1 * (ld ^ e3 * md ^ e4) : Nat) : Rat) ≤
      (((ln ^ e3 * mn ^ e4) * sd ^ e1 : Nat) : Rat) := by exact_mod_cast hnat
  have hc1 : ((sn ^ e1 * (ld ^ e3 * md ^ e4) : Nat) : Rat) =
      (sn : Rat) ^ e1 * ((ld : Rat) ^ e3 * (md : Rat) ^ e4) := by exact_mod_cast rfl
  have hc2 : (((ln ^ e3 * mn ^ e4) * sd ^ e1 : Nat) : Rat) =
      ((ln : Rat) ^ e3 * (mn : Rat) ^ e4) * (sd : Rat) ^ e1 := by exact_mod_cast rfl
  rw [hc1, hc2] at hcast
  exact hcast

theorem rat_two_pow_le_three_pow_of_nat
    (sn sd e1 tn td e2 rn rd eR ln ld eL mn md eM : Nat)
    (hsd : 0 < sd) (htd : 0 < td) (hrd : 0 < rd) (hld : 0 < ld) (hmd : 0 < md)
    (hnat : (sn ^ e1 * tn ^ e2) * (rd ^ eR * ld ^ eL * md ^ eM) ≤
            (rn ^ eR * ln ^ eL * mn ^ eM) * (sd ^ e1 * td ^ e2)) :
    ((sn : Rat) / (sd : Rat)) ^ e1 * ((tn : Rat) / (td : Rat)) ^ e2 ≤
      ((rn : Rat) / (rd : Rat)) ^ eR * ((ln : Rat) / (ld : Rat)) ^ eL * ((mn : Rat) / (md : Rat)) ^ eM := by
  have hsd_r : (0 : Rat) < (sd : Rat) := by exact_mod_cast hsd
  have htd_r : (0 : Rat) < (td : Rat) := by exact_mod_cast htd
  have hrd_r : (0 : Rat) < (rd : Rat) := by exact_mod_cast hrd
  have hld_r : (0 : Rat) < (ld : Rat) := by exact_mod_cast hld
  have hmd_r : (0 : Rat) < (md : Rat) := by exact_mod_cast hmd
  rw [rat_div_pow (sn : Rat) (sd : Rat) (by grind only) e1,
      rat_div_pow (tn : Rat) (td : Rat) (by grind only) e2,
      rat_div_pow (rn : Rat) (rd : Rat) (by grind only) eR,
      rat_div_pow (ln : Rat) (ld : Rat) (by grind only) eL,
      rat_div_pow (mn : Rat) (md : Rat) (by grind only) eM]
  have hdL : (0 : Rat) < (sd : Rat) ^ e1 * (td : Rat) ^ e2 :=
    Rat.mul_pos (rat_pow_pos hsd_r e1) (rat_pow_pos htd_r e2)
  have hdR : (0 : Rat) < (rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM :=
    Rat.mul_pos (Rat.mul_pos (rat_pow_pos hrd_r eR) (rat_pow_pos hld_r eL)) (rat_pow_pos hmd_r eM)
  apply rat_le_of_mul_le_mul_right hdL
  apply rat_le_of_mul_le_mul_right hdR
  have hs_ne : (sd : Rat) ^ e1 ≠ 0 := rat_pow_ne_zero (by grind only) e1
  have ht_ne : (td : Rat) ^ e2 ≠ 0 := rat_pow_ne_zero (by grind only) e2
  have hr_ne : (rd : Rat) ^ eR ≠ 0 := rat_pow_ne_zero (by grind only) eR
  have hl_ne : (ld : Rat) ^ eL ≠ 0 := rat_pow_ne_zero (by grind only) eL
  have hm_ne : (md : Rat) ^ eM ≠ 0 := rat_pow_ne_zero (by grind only) eM
  have hlhs : ((((sn : Rat) ^ e1 / (sd : Rat) ^ e1) * ((tn : Rat) ^ e2 / (td : Rat) ^ e2)) *
      ((sd : Rat) ^ e1 * (td : Rat) ^ e2)) * ((rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM) =
      ((sn : Rat) ^ e1 * (tn : Rat) ^ e2) * ((rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM) := by grind only
  have hrhs : (((((rn : Rat) ^ eR / (rd : Rat) ^ eR) * ((ln : Rat) ^ eL / (ld : Rat) ^ eL) *
      ((mn : Rat) ^ eM / (md : Rat) ^ eM)) *
      ((sd : Rat) ^ e1 * (td : Rat) ^ e2)) * ((rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM)) =
      ((rn : Rat) ^ eR * (ln : Rat) ^ eL * (mn : Rat) ^ eM) * ((sd : Rat) ^ e1 * (td : Rat) ^ e2) := by grind only
  rw [hlhs, hrhs]
  have hcast : (((sn ^ e1 * tn ^ e2) * (rd ^ eR * ld ^ eL * md ^ eM) : Nat) : Rat) ≤
      (((rn ^ eR * ln ^ eL * mn ^ eM) * (sd ^ e1 * td ^ e2) : Nat) : Rat) := by exact_mod_cast hnat
  have hc1 : (((sn ^ e1 * tn ^ e2) * (rd ^ eR * ld ^ eL * md ^ eM) : Nat) : Rat) =
      ((sn : Rat) ^ e1 * (tn : Rat) ^ e2) * ((rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM) := by
    exact_mod_cast rfl
  have hc2 : (((rn ^ eR * ln ^ eL * mn ^ eM) * (sd ^ e1 * td ^ e2) : Nat) : Rat) =
      ((rn : Rat) ^ eR * (ln : Rat) ^ eL * (mn : Rat) ^ eM) * ((sd : Rat) ^ e1 * (td : Rat) ^ e2) := by
    exact_mod_cast rfl
  rw [hc1, hc2] at hcast
  exact hcast

theorem rat_two_pow_le_four_pow_of_nat
    (sn sd e1 tn td e2 rn rd eR ln ld eL mn md eM qn qd eQ : Nat)
    (hsd : 0 < sd) (htd : 0 < td) (hrd : 0 < rd) (hld : 0 < ld) (hmd : 0 < md) (hqd : 0 < qd)
    (hnat : (sn ^ e1 * tn ^ e2) * (rd ^ eR * ld ^ eL * md ^ eM * qd ^ eQ) ≤
            (rn ^ eR * ln ^ eL * mn ^ eM * qn ^ eQ) * (sd ^ e1 * td ^ e2)) :
    ((sn : Rat) / (sd : Rat)) ^ e1 * ((tn : Rat) / (td : Rat)) ^ e2 ≤
      ((rn : Rat) / (rd : Rat)) ^ eR * ((ln : Rat) / (ld : Rat)) ^ eL *
        ((mn : Rat) / (md : Rat)) ^ eM * ((qn : Rat) / (qd : Rat)) ^ eQ := by
  have hsd_r : (0 : Rat) < (sd : Rat) := by exact_mod_cast hsd
  have htd_r : (0 : Rat) < (td : Rat) := by exact_mod_cast htd
  have hrd_r : (0 : Rat) < (rd : Rat) := by exact_mod_cast hrd
  have hld_r : (0 : Rat) < (ld : Rat) := by exact_mod_cast hld
  have hmd_r : (0 : Rat) < (md : Rat) := by exact_mod_cast hmd
  have hqd_r : (0 : Rat) < (qd : Rat) := by exact_mod_cast hqd
  rw [rat_div_pow (sn : Rat) (sd : Rat) (by grind only) e1,
      rat_div_pow (tn : Rat) (td : Rat) (by grind only) e2,
      rat_div_pow (rn : Rat) (rd : Rat) (by grind only) eR,
      rat_div_pow (ln : Rat) (ld : Rat) (by grind only) eL,
      rat_div_pow (mn : Rat) (md : Rat) (by grind only) eM,
      rat_div_pow (qn : Rat) (qd : Rat) (by grind only) eQ]
  have hdL : (0 : Rat) < (sd : Rat) ^ e1 * (td : Rat) ^ e2 :=
    Rat.mul_pos (rat_pow_pos hsd_r e1) (rat_pow_pos htd_r e2)
  have hdR : (0 : Rat) < (rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM * (qd : Rat) ^ eQ :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (rat_pow_pos hrd_r eR) (rat_pow_pos hld_r eL)) (rat_pow_pos hmd_r eM))
      (rat_pow_pos hqd_r eQ)
  apply rat_le_of_mul_le_mul_right hdL
  apply rat_le_of_mul_le_mul_right hdR
  have hs_ne : (sd : Rat) ^ e1 ≠ 0 := rat_pow_ne_zero (by grind only) e1
  have ht_ne : (td : Rat) ^ e2 ≠ 0 := rat_pow_ne_zero (by grind only) e2
  have hr_ne : (rd : Rat) ^ eR ≠ 0 := rat_pow_ne_zero (by grind only) eR
  have hl_ne : (ld : Rat) ^ eL ≠ 0 := rat_pow_ne_zero (by grind only) eL
  have hm_ne : (md : Rat) ^ eM ≠ 0 := rat_pow_ne_zero (by grind only) eM
  have hq_ne : (qd : Rat) ^ eQ ≠ 0 := rat_pow_ne_zero (by grind only) eQ
  have hlhs : ((((sn : Rat) ^ e1 / (sd : Rat) ^ e1) * ((tn : Rat) ^ e2 / (td : Rat) ^ e2)) *
      ((sd : Rat) ^ e1 * (td : Rat) ^ e2)) *
      ((rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM * (qd : Rat) ^ eQ) =
      ((sn : Rat) ^ e1 * (tn : Rat) ^ e2) *
      ((rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM * (qd : Rat) ^ eQ) := by grind only
  have hrhs : ((((((rn : Rat) ^ eR / (rd : Rat) ^ eR) * ((ln : Rat) ^ eL / (ld : Rat) ^ eL) *
      ((mn : Rat) ^ eM / (md : Rat) ^ eM) * ((qn : Rat) ^ eQ / (qd : Rat) ^ eQ)) *
      ((sd : Rat) ^ e1 * (td : Rat) ^ e2)) *
      ((rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM * (qd : Rat) ^ eQ))) =
      ((rn : Rat) ^ eR * (ln : Rat) ^ eL * (mn : Rat) ^ eM * (qn : Rat) ^ eQ) *
      ((sd : Rat) ^ e1 * (td : Rat) ^ e2) := by grind only
  rw [hlhs, hrhs]
  have hcast : (((sn ^ e1 * tn ^ e2) * (rd ^ eR * ld ^ eL * md ^ eM * qd ^ eQ) : Nat) : Rat) ≤
      (((rn ^ eR * ln ^ eL * mn ^ eM * qn ^ eQ) * (sd ^ e1 * td ^ e2) : Nat) : Rat) := by exact_mod_cast hnat
  have hc1 : (((sn ^ e1 * tn ^ e2) * (rd ^ eR * ld ^ eL * md ^ eM * qd ^ eQ) : Nat) : Rat) =
      ((sn : Rat) ^ e1 * (tn : Rat) ^ e2) *
      ((rd : Rat) ^ eR * (ld : Rat) ^ eL * (md : Rat) ^ eM * (qd : Rat) ^ eQ) := by exact_mod_cast rfl
  have hc2 : (((rn ^ eR * ln ^ eL * mn ^ eM * qn ^ eQ) * (sd ^ e1 * td ^ e2) : Nat) : Rat) =
      ((rn : Rat) ^ eR * (ln : Rat) ^ eL * (mn : Rat) ^ eM * (qn : Rat) ^ eQ) *
      ((sd : Rat) ^ e1 * (td : Rat) ^ e2) := by exact_mod_cast rfl
  rw [hc1, hc2] at hcast
  exact hcast

/-! ## Section 2: Coin-Flip Second-Moment Retained-Set Cut Lemma (`retained_set_cut_exists`) -/

private theorem pow2_pos : ∀ n : Nat, 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by have := pow2_pos n; rw [Nat.pow_succ]; omega

private theorem pow2_succ_add (n : Nat) : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
  rw [Nat.pow_succ]; omega

def coinBit : ∀ (n : Nat), Fin (2 ^ n) → Fin n → Bool
  | 0, _, u => Fin.elim0 u
  | n + 1, k, u =>
    if hk : k.val < 2 ^ n then
      if hu : u.val < n then coinBit n ⟨k.val, hk⟩ ⟨u.val, hu⟩ else false
    else
      if hu : u.val < n then
        coinBit n ⟨k.val - 2 ^ n, by have := k.isLt; have := pow2_succ_add n; omega⟩ ⟨u.val, hu⟩
      else true

def coinZ (n : Nat) (k : Fin (2 ^ n)) (u : Fin n) : Rat :=
  if coinBit n k u then (1 : Rat) / 2 else -((1 : Rat) / 2)

private theorem coinZ_sq (n : Nat) (k : Fin (2 ^ n)) (u : Fin n) :
    coinZ n k u * coinZ n k u = (1 : Rat) / 4 := by
  unfold coinZ
  cases coinBit n k u <;> grind only

private theorem coinBit_lo {n : Nat} (i : Fin (2 ^ n)) (u : Fin (n + 1)) :
    coinBit (n + 1) ⟨i.val, by have := i.isLt; have := pow2_succ_add n; omega⟩ u =
      (if hu : u.val < n then coinBit n i ⟨u.val, hu⟩ else false) := by
  conv => lhs; unfold coinBit
  dsimp only
  rw [wd_dite_true i.isLt]

private theorem coinBit_hi {n : Nat} (j : Fin (2 ^ n)) (u : Fin (n + 1)) :
    coinBit (n + 1) ⟨2 ^ n + j.val, by have := j.isLt; have := pow2_succ_add n; omega⟩ u =
      (if hu : u.val < n then coinBit n j ⟨u.val, hu⟩ else true) := by
  conv => lhs; unfold coinBit
  dsimp only
  have hnot : ¬ (2 ^ n + j.val < 2 ^ n) := by omega
  rw [wd_dite_false hnot]
  by_cases hu : u.val < n
  · rw [wd_dite_true hu, wd_dite_true hu]
    have hidx : (⟨2 ^ n + j.val - 2 ^ n, by have := j.isLt; have := pow2_succ_add n; omega⟩ : Fin (2 ^ n)) = j := by
      apply Fin.ext; dsimp only; omega
    rw [hidx]
  · rw [wd_dite_false hu, wd_dite_false hu]

private theorem sum_coinZ : ∀ (n : Nat) (u : Fin n),
    sumFinRat (2 ^ n) (fun k => coinZ n k u) = 0
  | 0, u => Fin.elim0 u
  | n + 1, u => by
    rw [sumFinRat_split_at (2 ^ n) (2 ^ n) (pow2_succ_add n)]
    by_cases hu : u.val < n
    · have h1 : sumFinRat (2 ^ n) (fun i =>
          coinZ (n + 1) ⟨i.val, by have := i.isLt; have := pow2_succ_add n; omega⟩ u) =
          sumFinRat (2 ^ n) (fun i => coinZ n i ⟨u.val, hu⟩) := by
        apply sumFinRat_congr; intro i
        unfold coinZ; rw [coinBit_lo, wd_dite_true hu]
      have h2 : sumFinRat (2 ^ n) (fun j =>
          coinZ (n + 1) ⟨2 ^ n + j.val, by have := j.isLt; have := pow2_succ_add n; omega⟩ u) =
          sumFinRat (2 ^ n) (fun j => coinZ n j ⟨u.val, hu⟩) := by
        apply sumFinRat_congr; intro j
        unfold coinZ; rw [coinBit_hi, wd_dite_true hu]
      rw [h1, h2, sum_coinZ n ⟨u.val, hu⟩]; grind only
    · have h1 : sumFinRat (2 ^ n) (fun i =>
          coinZ (n + 1) ⟨i.val, by have := i.isLt; have := pow2_succ_add n; omega⟩ u) =
          sumFinRat (2 ^ n) (fun _ => -((1 : Rat) / 2)) := by
        apply sumFinRat_congr; intro i
        unfold coinZ; rw [coinBit_lo, wd_dite_false hu]; simp
      have h2 : sumFinRat (2 ^ n) (fun j =>
          coinZ (n + 1) ⟨2 ^ n + j.val, by have := j.isLt; have := pow2_succ_add n; omega⟩ u) =
          sumFinRat (2 ^ n) (fun _ => (1 : Rat) / 2) := by
        apply sumFinRat_congr; intro j
        unfold coinZ; rw [coinBit_hi, wd_dite_false hu]; simp
      rw [h1, h2, sumFinRat_const, sumFinRat_const]; grind only

private theorem sum_coinZ_mul_ne : ∀ (n : Nat) (u v : Fin n), u ≠ v →
    sumFinRat (2 ^ n) (fun k => coinZ n k u * coinZ n k v) = 0
  | 0, u, _, _ => Fin.elim0 u
  | n + 1, u, v, hne => by
    rw [sumFinRat_split_at (2 ^ n) (2 ^ n) (pow2_succ_add n)]
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · have hne' : (⟨u.val, hu⟩ : Fin n) ≠ ⟨v.val, hv⟩ := fun h =>
        hne (Fin.ext (congrArg (fun x => x.val) h))
      have h1 : sumFinRat (2 ^ n) (fun i =>
          coinZ (n + 1) ⟨i.val, by have := i.isLt; have := pow2_succ_add n; omega⟩ u *
          coinZ (n + 1) ⟨i.val, by have := i.isLt; have := pow2_succ_add n; omega⟩ v) =
          sumFinRat (2 ^ n) (fun i => coinZ n i ⟨u.val, hu⟩ * coinZ n i ⟨v.val, hv⟩) := by
        apply sumFinRat_congr; intro i
        unfold coinZ; rw [coinBit_lo, coinBit_lo, wd_dite_true hu, wd_dite_true hv]
      have h2 : sumFinRat (2 ^ n) (fun j =>
          coinZ (n + 1) ⟨2 ^ n + j.val, by have := j.isLt; have := pow2_succ_add n; omega⟩ u *
          coinZ (n + 1) ⟨2 ^ n + j.val, by have := j.isLt; have := pow2_succ_add n; omega⟩ v) =
          sumFinRat (2 ^ n) (fun j => coinZ n j ⟨u.val, hu⟩ * coinZ n j ⟨v.val, hv⟩) := by
        apply sumFinRat_congr; intro j
        unfold coinZ; rw [coinBit_hi, coinBit_hi, wd_dite_true hu, wd_dite_true hv]
      rw [h1, h2, sum_coinZ_mul_ne n _ _ hne']; grind only
    · have h1 : sumFinRat (2 ^ n) (fun i =>
          coinZ (n + 1) ⟨i.val, by have := i.isLt; have := pow2_succ_add n; omega⟩ u *
          coinZ (n + 1) ⟨i.val, by have := i.isLt; have := pow2_succ_add n; omega⟩ v) =
          sumFinRat (2 ^ n) (fun i => coinZ n i ⟨u.val, hu⟩ * (-((1 : Rat) / 2))) := by
        apply sumFinRat_congr; intro i
        unfold coinZ; rw [coinBit_lo, coinBit_lo, wd_dite_true hu, wd_dite_false hv]; simp
      have h2 : sumFinRat (2 ^ n) (fun j =>
          coinZ (n + 1) ⟨2 ^ n + j.val, by have := j.isLt; have := pow2_succ_add n; omega⟩ u *
          coinZ (n + 1) ⟨2 ^ n + j.val, by have := j.isLt; have := pow2_succ_add n; omega⟩ v) =
          sumFinRat (2 ^ n) (fun j => coinZ n j ⟨u.val, hu⟩ * ((1 : Rat) / 2)) := by
        apply sumFinRat_congr; intro j
        unfold coinZ; rw [coinBit_hi, coinBit_hi, wd_dite_true hu, wd_dite_false hv]; simp
      rw [h1, h2, sumFinRat_mul_right, sumFinRat_mul_right, sum_coinZ n ⟨u.val, hu⟩]; grind only
    · have h1 : sumFinRat (2 ^ n) (fun i =>
          coinZ (n + 1) ⟨i.val, by have := i.isLt; have := pow2_succ_add n; omega⟩ u *
          coinZ (n + 1) ⟨i.val, by have := i.isLt; have := pow2_succ_add n; omega⟩ v) =
          sumFinRat (2 ^ n) (fun i => (-((1 : Rat) / 2)) * coinZ n i ⟨v.val, hv⟩) := by
        apply sumFinRat_congr; intro i
        unfold coinZ; rw [coinBit_lo, coinBit_lo, wd_dite_false hu, wd_dite_true hv]; simp
      have h2 : sumFinRat (2 ^ n) (fun j =>
          coinZ (n + 1) ⟨2 ^ n + j.val, by have := j.isLt; have := pow2_succ_add n; omega⟩ u *
          coinZ (n + 1) ⟨2 ^ n + j.val, by have := j.isLt; have := pow2_succ_add n; omega⟩ v) =
          sumFinRat (2 ^ n) (fun j => ((1 : Rat) / 2) * coinZ n j ⟨v.val, hv⟩) := by
        apply sumFinRat_congr; intro j
        unfold coinZ; rw [coinBit_hi, coinBit_hi, wd_dite_false hu, wd_dite_true hv]; simp
      rw [h1, h2, sumFinRat_mul_left, sumFinRat_mul_left, sum_coinZ n ⟨v.val, hv⟩]; grind only
    · exfalso
      apply hne; apply Fin.ext
      have := u.isLt; have := v.isLt; omega

private theorem mask_coin_centered_eq {N : Nat} (S : Fin N → Bool) (k : Fin (2 ^ N)) :
    ((maskCard (fun u => S u && coinBit N k u) : Nat) : Rat) - ((maskCard S : Nat) : Rat) / 2 =
      sumFinRat N (fun u => if S u then coinZ N k u else 0) := by
  rw [maskCard_toRat, maskCard_toRat]
  have hdiv : sumFinRat N (fun x => if S x then (1 : Rat) else 0) / 2 =
      sumFinRat N (fun x => (if S x then (1 : Rat) else 0) * ((1 : Rat) / 2)) := by
    rw [sumFinRat_mul_right]; grind only
  rw [hdiv, ← sumFinRat_sub]
  apply sumFinRat_congr; intro u
  unfold coinZ
  cases S u <;> cases coinBit N k u <;> simp <;> grind only

theorem sum_mask_coin_variance {N : Nat} (S : Fin N → Bool) :
    sumFinRat (2 ^ N) (fun k =>
      (((maskCard (fun u => S u && coinBit N k u) : Nat) : Rat) - ((maskCard S : Nat) : Rat) / 2) *
      (((maskCard (fun u => S u && coinBit N k u) : Nat) : Rat) - ((maskCard S : Nat) : Rat) / 2)) =
    ((maskCard S : Nat) : Rat) * ((1 : Rat) / 4) * ((2 ^ N : Nat) : Rat) := by
  have hexp : ∀ k : Fin (2 ^ N),
      (((maskCard (fun u => S u && coinBit N k u) : Nat) : Rat) - ((maskCard S : Nat) : Rat) / 2) *
      (((maskCard (fun u => S u && coinBit N k u) : Nat) : Rat) - ((maskCard S : Nat) : Rat) / 2) =
      sumFinRat N (fun u => sumFinRat N (fun v =>
        (if S u then coinZ N k u else 0) * (if S v then coinZ N k v else 0))) := by
    intro k
    rw [mask_coin_centered_eq, ← sumFinRat_mul_right]
    apply sumFinRat_congr; intro u
    rw [← sumFinRat_mul_left]
  rw [sumFinRat_congr hexp, sumFinRat_swap (2 ^ N) N]
  have hrow : ∀ u : Fin N,
      sumFinRat (2 ^ N) (fun k => sumFinRat N (fun v =>
        (if S u then coinZ N k u else 0) * (if S v then coinZ N k v else 0))) =
      (if S u then (1 : Rat) else 0) * (((1 : Rat) / 4) * ((2 ^ N : Nat) : Rat)) := by
    intro u
    rw [sumFinRat_swap (2 ^ N) N]
    have hpair : ∀ v : Fin N,
        sumFinRat (2 ^ N) (fun k =>
          (if S u then coinZ N k u else 0) * (if S v then coinZ N k v else 0)) =
        if v = u then (if S u then (1 : Rat) else 0) * (((1 : Rat) / 4) * ((2 ^ N : Nat) : Rat)) else 0 := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        cases hSu : S v
        · simp only [Bool.false_eq_true, ↓reduceIte, Rat.zero_mul, sumFinRat_const, Rat.mul_zero]
        · simp only [↓reduceIte]
          have hsq : (fun k : Fin (2 ^ N) => coinZ N k v * coinZ N k v) = fun _ => (1 : Rat) / 4 := by
            funext k; exact coinZ_sq N k v
          rw [hsq, sumFinRat_const]; grind only
      · simp only [hvu, ↓reduceIte]
        cases hSu : S u <;> cases hSv : S v
        · simp only [Bool.false_eq_true, ↓reduceIte, sumFinRat_const, Rat.mul_zero]
        · simp only [Bool.false_eq_true, ↓reduceIte, Rat.zero_mul, sumFinRat_const, Rat.mul_zero]
        · simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_zero, sumFinRat_const]
        · simp only [↓reduceIte]
          exact sum_coinZ_mul_ne N u v (fun h => hvu h.symm)
    rw [sumFinRat_congr hpair, sumFinRat_single]
  rw [sumFinRat_congr hrow, sumFinRat_mul_right, ← maskCard_toRat]
  grind only

private theorem sumFinRat_pigeonhole_le {M : Nat} {c : Rat} {f : Fin M → Rat}
    (hM : 1 ≤ M) (hsum : sumFinRat M f ≤ (M : Rat) * c) :
    ∃ i : Fin M, f i ≤ c := by
  have hneg : (M : Rat) * (-c) ≤ sumFinRat M (fun i => -f i) := by
    have h1 : sumFinRat M (fun i => -f i) = (-1 : Rat) * sumFinRat M f := by
      rw [← sumFinRat_mul_left]
      apply sumFinRat_congr; intro i; grind only
    rw [h1]; grind only
  obtain ⟨i, hi⟩ := sumFinRat_pigeonhole_ge hM hneg
  exact ⟨i, by grind only⟩

theorem bipRedDensity_ge_of_minDeg {N : Nat} (G : SimpleGraph N)
    {X_0 Y : Fin N → Bool} {p_ret : Rat}
    (hY : 1 ≤ maskCard Y)
    (hmin : ∀ x : Fin N, X_0 x = true →
      p_ret * ((maskCard Y : Nat) : Rat) ≤
        ((maskCard (fun y => Y y && G.adj x y) : Nat) : Rat))
    {X' : Fin N → Bool} (hsub : SubMask X' X_0) (hX' : 1 ≤ maskCard X') :
    p_ret ≤ bipRedDensity G X' Y := by
  unfold bipRedDensity
  have hden_nat : 0 < maskCard X' * maskCard Y := Nat.mul_pos (by omega) (by omega)
  have hden_pos : (0 : Rat) < ((maskCard X' * maskCard Y : Nat) : Rat) := by exact_mod_cast hden_nat
  rw [rat_le_div_iff hden_pos]
  have hbip_eq : ((bipRedEdges G X' Y : Nat) : Rat) =
      sumFinRat N (fun x =>
        if X' x then ((maskCard (fun y => Y y && G.adj x y) : Nat) : Rat) else 0) := by
    unfold bipRedEdges maskCard
    rw [sumFinNat_toRat]
    apply sumFinRat_congr; intro x
    cases hXx : X' x
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h0 : sumFinNat N (fun _ => 0) = 0 := by rw [sumFinNat_const]; omega
      rw [h0]; exact_mod_cast rfl
    · simp only [Bool.true_and, ↓reduceIte]
  rw [hbip_eq]
  have hrow_ge : sumFinRat N (fun x => if X' x then p_ret * ((maskCard Y : Nat) : Rat) else 0) ≤
      sumFinRat N (fun x =>
        if X' x then ((maskCard (fun y => Y y && G.adj x y) : Nat) : Rat) else 0) := by
    apply sumFinRat_le; intro x
    cases hXx : X' x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
    · simp only [↓reduceIte]; exact hmin x (hsub x hXx)
  have hlhs_eq : sumFinRat N (fun x => if X' x then p_ret * ((maskCard Y : Nat) : Rat) else 0) =
      p_ret * ((maskCard X' * maskCard Y : Nat) : Rat) := by
    have h1 : (fun x : Fin N => if X' x then p_ret * ((maskCard Y : Nat) : Rat) else 0) =
        (fun x : Fin N => (if X' x then (1 : Rat) else 0) * (p_ret * ((maskCard Y : Nat) : Rat))) := by
      funext x; cases X' x <;> simp
    rw [h1, sumFinRat_mul_right, ← maskCard_toRat]
    have hcast : ((maskCard X' * maskCard Y : Nat) : Rat) =
        ((maskCard X' : Nat) : Rat) * ((maskCard Y : Nat) : Rat) := by exact_mod_cast rfl
    rw [hcast]; grind only
  rw [← hlhs_eq]; exact hrow_ge

theorem retained_set_cut_exists {N : Nat} (G : SimpleGraph N)
    {p_0 ε : Rat} (hp0_le1 : p_0 ≤ 1) (hε_pos : 0 < ε) (hε_le : ε ≤ (1 : Rat) / 3)
    (hN_large : (160 : Rat) / (ε * ε) ≤ (N : Rat))
    (hdeg : ∀ x : Fin N, p_0 * (((N - 1 : Nat) : Rat)) ≤ ((maskCard (fun y => G.adj x y) : Nat) : Rat)) :
    ∃ X_0 Y : Fin N → Bool,
      DisjointMask X_0 Y ∧
      1 ≤ maskCard X_0 ∧ 1 ≤ maskCard Y ∧
      (N : Rat) / 4 ≤ ((maskCard X_0 : Nat) : Rat) ∧
      (N : Rat) / 3 ≤ ((maskCard Y : Nat) : Rat) ∧
      ∀ X' : Fin N → Bool, SubMask X' X_0 → 1 ≤ maskCard X' →
        p_0 - ε ≤ bipRedDensity G X' Y := by
  have hε2_pos : 0 < ε * ε := Rat.mul_pos hε_pos hε_pos
  have hε2_ne : ε * ε ≠ 0 := by grind only
  have hN_ge160 : (160 : Rat) ≤ (N : Rat) := by
    have hε2_le1 : ε * ε ≤ 1 := by
      have hm := rat_mul_le_mul hε_le hε_le (by grind only) (by grind only)
      grind only
    have hm := (rat_div_le_iff hε2_pos).mp hN_large
    have hm2 := rat_mul_le_mul_left hε2_le1 (nat_cast_nonneg N)
    grind only
  have hN_pos : (0 : Rat) < (N : Rat) := by grind only
  have hM_pos_nat : 1 ≤ 2 ^ N := pow2_pos N
  let Y_k : Fin (2 ^ N) → Fin N → Bool := fun k u => coinBit N k u
  let sizeOk : Fin (2 ^ N) → Bool := fun k =>
    decide (((N : Rat) / 2 - ε * (N : Rat) / 4) ≤ ((maskCard (Y_k k) : Nat) : Rat)) &&
    decide (((maskCard (Y_k k) : Nat) : Rat) ≤ ((N : Rat) / 2 + ε * (N : Rat) / 4))
  let degOk : Fin (2 ^ N) → Fin N → Bool := fun k x =>
    decide ((p_0 - ε) * ((maskCard (Y_k k) : Nat) : Rat) ≤
      ((maskCard (fun y => Y_k k y && G.adj x y) : Nat) : Rat))
  let penSize : Fin (2 ^ N) → Rat := fun k => if sizeOk k then 0 else (64 : Rat) / (ε * ε)
  let penDeg : Fin (2 ^ N) → Rat := fun k =>
    sumFinRat N (fun x => if sizeOk k && !degOk k x then 1 else 0)
  have hvar_all := sum_mask_coin_variance (N := N) (fun _ => true)
  have hcard_full_eq : maskCard (fun _ : Fin N => true) = N := maskCard_full N
  have hpenSize_pt : ∀ k : Fin (2 ^ N),
      penSize k * ((ε * (N : Rat) / 4) * (ε * (N : Rat) / 4)) ≤
      ((64 : Rat) / (ε * ε)) *
        ((((maskCard (fun u => true && coinBit N k u) : Nat) : Rat) - ((maskCard (fun _ : Fin N => true) : Nat) : Rat) / 2) *
         (((maskCard (fun u => true && coinBit N k u) : Nat) : Rat) - ((maskCard (fun _ : Fin N => true) : Nat) : Rat) / 2)) := by
    intro k
    have htrue_and : (fun u : Fin N => true && coinBit N k u) = Y_k k := by funext u; simp [Y_k]
    rw [htrue_and, hcard_full_eq]
    dsimp only [penSize]
    cases hok : sizeOk k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let d := ((maskCard (Y_k k) : Nat) : Rat) - (N : Rat) / 2
      have hbig : ε * (N : Rat) / 4 ≤ d ∨ ε * (N : Rat) / 4 ≤ -d := by
        by_cases h1 : ((N : Rat) / 2 - ε * (N : Rat) / 4) ≤ ((maskCard (Y_k k) : Nat) : Rat)
        · left
          have h2 : ¬ (((maskCard (Y_k k) : Nat) : Rat) ≤ ((N : Rat) / 2 + ε * (N : Rat) / 4)) := by
            intro h2
            have htrue : sizeOk k = true := by
              dsimp only [sizeOk]
              rw [decide_eq_true h1, decide_eq_true h2]; rfl
            rw [htrue] at hok; contradiction
          dsimp only [d]; grind only
        · right; dsimp only [d]; grind only
      have hdsq : (ε * (N : Rat) / 4) * (ε * (N : Rat) / 4) ≤ d * d := by
        have hrad_nn : 0 ≤ ε * (N : Rat) / 4 := rat_div_nonneg (Rat.mul_nonneg (by grind only) (by grind only)) (by grind only)
        cases hbig with
        | inl hp =>
          have hd_nn : 0 ≤ d := Rat.le_trans hrad_nn hp
          exact rat_mul_le_mul hp hp hrad_nn hd_nn
        | inr hn =>
          have hnd_nn : 0 ≤ -d := Rat.le_trans hrad_nn hn
          have hm := rat_mul_le_mul hn hn hrad_nn hnd_nn
          have hneg_sq : (-d) * (-d) = d * d := by grind only
          rw [hneg_sq] at hm; exact hm
      exact rat_mul_le_mul_left hdsq (rat_div_nonneg (by grind only) hε2_pos)
    · simp only [↓reduceIte, Rat.zero_mul]
      have hd_sq_nn : 0 ≤ (((maskCard (Y_k k) : Nat) : Rat) - (N : Rat) / 2) *
          (((maskCard (Y_k k) : Nat) : Rat) - (N : Rat) / 2) := by
        let z := ((maskCard (Y_k k) : Nat) : Rat) - (N : Rat) / 2
        by_cases hz : 0 ≤ z
        · exact Rat.mul_nonneg hz hz
        · have hnz : 0 ≤ -z := by dsimp only [z] at *; grind only
          have hm := Rat.mul_nonneg hnz hnz; dsimp only [z] at hm; grind only
      exact Rat.mul_nonneg (rat_div_nonneg (by grind only) hε2_pos) hd_sq_nn
  have hsum_penSize_mul := sumFinRat_le hpenSize_pt
  rw [sumFinRat_mul_right, sumFinRat_mul_left, hvar_all, hcard_full_eq] at hsum_penSize_mul
  have hrad_pos : 0 < (ε * (N : Rat) / 4) * (ε * (N : Rat) / 4) := by
    have hr1 : 0 < ε * (N : Rat) / 4 := rat_div_pos (Rat.mul_pos hε_pos hN_pos) (by grind only)
    exact Rat.mul_pos hr1 hr1
  have hsum_penSize : sumFinRat (2 ^ N) penSize ≤ ((4 : Rat) / (ε * ε)) * ((2 ^ N : Nat) : Rat) := by
    apply rat_le_of_mul_le_mul_right hrad_pos
    have hrhs_le : (((64 : Rat) / (ε * ε)) * ((N : Rat) * ((1 : Rat) / 4) * ((2 ^ N : Nat) : Rat))) ≤
        (((4 : Rat) / (ε * ε)) * ((2 ^ N : Nat) : Rat)) * ((ε * (N : Rat) / 4) * (ε * (N : Rat) / 4)) := by
      have hm := (rat_div_le_iff hε2_pos).mp hN_large
      have hfac_nn : 0 ≤ ((4 : Rat) / (ε * ε)) * ((2 ^ N : Nat) : Rat) * ((N : Rat) / 16) :=
        Rat.mul_nonneg (Rat.mul_nonneg (rat_div_nonneg (by grind only) hε2_pos)
          (nat_cast_nonneg (2 ^ N))) (by grind only)
      have hm2 := rat_mul_le_mul_left hm hfac_nn
      have hcan : (64 : Rat) / (ε * ε) * (ε * ε) = 64 := rat_div_mul_cancel hε2_ne
      have hcan4 : (4 : Rat) / (ε * ε) * (ε * ε) = 4 := rat_div_mul_cancel hε2_ne
      grind only
    exact Rat.le_trans hsum_penSize_mul hrhs_le
  have hpenDeg_x : ∀ x : Fin N,
      sumFinRat (2 ^ N) (fun k => if sizeOk k && !degOk k x then (1 : Rat) else 0) *
        ((ε * (N : Rat) / 8) * (ε * (N : Rat) / 8)) ≤
      (N : Rat) * ((1 : Rat) / 4) * ((2 ^ N : Nat) : Rat) := by
    intro x
    let Sx : Fin N → Bool := fun y => G.adj x y
    have hvar_x := sum_mask_coin_variance (N := N) Sx
    have hcard_Sx_le : ((maskCard Sx : Nat) : Rat) ≤ (N : Rat) := by
      have hm : maskCard Sx ≤ maskCard (fun _ : Fin N => true) := maskCard_mono (fun _ _ => rfl)
      rw [maskCard_full] at hm; exact_mod_cast hm
    have hcard_Sx_ge : p_0 * (((N - 1 : Nat) : Rat)) ≤ ((maskCard Sx : Nat) : Rat) := hdeg x
    have hN1_eq : (((N - 1 : Nat) : Rat)) = (N : Rat) - 1 := by
      have h4 : 4 ≤ N := by
        exact Classical.byContradiction fun hlt => by
          have hle3 : (N : Rat) ≤ 3 := by exact_mod_cast (by omega : N ≤ 3)
          grind only
      have hn1 : (N - 1) + 1 = N := by omega
      have hc : (((N - 1 : Nat) : Rat)) + 1 = (N : Rat) := by exact_mod_cast hn1
      grind only
    rw [hN1_eq] at hcard_Sx_ge
    have hpt_x : ∀ k : Fin (2 ^ N),
        (if sizeOk k && !degOk k x then (1 : Rat) else 0) *
          ((ε * (N : Rat) / 8) * (ε * (N : Rat) / 8)) ≤
        (((maskCard (fun y => Sx y && coinBit N k y) : Nat) : Rat) - ((maskCard Sx : Nat) : Rat) / 2) *
        (((maskCard (fun y => Sx y && coinBit N k y) : Nat) : Rat) - ((maskCard Sx : Nat) : Rat) / 2) := by
      intro k
      have hcomm_and : (fun y : Fin N => Sx y && coinBit N k y) = (fun y : Fin N => Y_k k y && G.adj x y) := by
        funext y; dsimp only [Sx, Y_k]; cases G.adj x y <;> cases coinBit N k y <;> rfl
      rw [hcomm_and]
      cases hbad : (sizeOk k && !degOk k x)
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.zero_mul]
        let z := ((maskCard (fun y => Y_k k y && G.adj x y) : Nat) : Rat) - ((maskCard Sx : Nat) : Rat) / 2
        by_cases hz : 0 ≤ z
        · exact Rat.mul_nonneg hz hz
        · have hnz : 0 ≤ -z := by dsimp only [z] at *; grind only
          have hm := Rat.mul_nonneg hnz hnz; dsimp only [z] at hm; grind only
      · simp only [↓reduceIte, Rat.one_mul]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad
        obtain ⟨hsz, hndeg⟩ := hbad
        dsimp only [sizeOk] at hsz
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
        dsimp only [degOk] at hndeg
        simp only [decide_eq_false_iff_not] at hndeg
        have hY_hi : ((maskCard (Y_k k) : Nat) : Rat) ≤ (N : Rat) / 2 + ε * (N : Rat) / 4 := hsz.2
        have hY_nn : (0 : Rat) ≤ ((maskCard (Y_k k) : Nat) : Rat) := nat_cast_nonneg _
        have hgap : ε * (N : Rat) / 8 ≤
            ((maskCard Sx : Nat) : Rat) / 2 - ((maskCard (fun y => Y_k k y && G.adj x y) : Nat) : Rat) := by
          by_cases hp_sub : 0 ≤ p_0 - ε
          · have hm_y := rat_mul_le_mul_left hY_hi hp_sub
            have hp_quarter : (p_0 - ε) * ((N : Rat) / 2 + ε * (N : Rat) / 4) ≤ p_0 * (N : Rat) / 2 - ε * (N : Rat) / 4 := by
              have h1 : 0 ≤ (1 - p_0 + ε) * (ε * (N : Rat) / 4) :=
                Rat.mul_nonneg (by grind only) (rat_div_nonneg (Rat.mul_nonneg (by grind only) (by grind only)) (by grind only))
              grind only
            have hεN_ge4 : 4 ≤ ε * (N : Rat) := by
              have hm1 := (rat_div_le_iff hε2_pos).mp hN_large
              have hid : (N : Rat) * (ε * ε) = ε * (ε * (N : Rat)) := by grind only
              rw [hid] at hm1
              have hε_le1 : ε ≤ 1 := by grind only
              have hm2 := rat_mul_le_mul_right hε_le1 (Rat.mul_nonneg (by grind only : 0 ≤ ε) (by grind only : 0 ≤ (N : Rat)))
              grind only
            grind only
          · exfalso
            have hneg_prod : (p_0 - ε) * ((maskCard (Y_k k) : Nat) : Rat) ≤ 0 := by
              have hm := rat_mul_le_mul_right (by grind only : p_0 - ε ≤ 0) hY_nn
              rw [Rat.zero_mul] at hm; exact hm
            have hdeg_nn : (0 : Rat) ≤ ((maskCard (fun y => Y_k k y && G.adj x y) : Nat) : Rat) :=
              nat_cast_nonneg _
            exact hndeg (Rat.le_trans hneg_prod hdeg_nn)
        have hr8_nn : 0 ≤ ε * (N : Rat) / 8 := rat_div_nonneg (Rat.mul_nonneg (by grind only) (by grind only)) (by grind only)
        have hmsq := rat_mul_le_mul hgap hgap hr8_nn (Rat.le_trans hr8_nn hgap)
        grind only
    rw [← sumFinRat_mul_right]
    refine Rat.le_trans (sumFinRat_le hpt_x) ?_
    rw [hvar_x]
    exact rat_mul_le_mul_right (rat_mul_le_mul_right hcard_Sx_le (by grind only))
      (nat_cast_nonneg (2 ^ N))
  have hr8_pos : 0 < (ε * (N : Rat) / 8) * (ε * (N : Rat) / 8) := by
    have h1 : 0 < ε * (N : Rat) / 8 := rat_div_pos (Rat.mul_pos hε_pos hN_pos) (by grind only)
    exact Rat.mul_pos h1 h1
  have hsum_penDeg : sumFinRat (2 ^ N) penDeg ≤ ((16 : Rat) / (ε * ε)) * ((2 ^ N : Nat) : Rat) := by
    dsimp only [penDeg]
    rw [sumFinRat_swap (2 ^ N) N]
    apply rat_le_of_mul_le_mul_right hr8_pos
    rw [← sumFinRat_mul_right]
    have hsum_x := sumFinRat_le hpenDeg_x
    rw [sumFinRat_const] at hsum_x
    have hrhs_eq : (((16 : Rat) / (ε * ε)) * ((2 ^ N : Nat) : Rat)) * ((ε * (N : Rat) / 8) * (ε * (N : Rat) / 8)) =
        (N : Rat) * ((N : Rat) * ((1 : Rat) / 4) * ((2 ^ N : Nat) : Rat)) := by
      have hcan : (16 : Rat) / (ε * ε) * (ε * ε) = 16 := rat_div_mul_cancel hε2_ne
      grind only
    rw [hrhs_eq]; exact hsum_x
  have htot_pen : sumFinRat (2 ^ N) (fun k => penSize k + penDeg k) ≤
      ((2 ^ N : Nat) : Rat) * ((20 : Rat) / (ε * ε)) := by
    rw [sumFinRat_add]
    have hadd : ((4 : Rat) / (ε * ε)) * ((2 ^ N : Nat) : Rat) + ((16 : Rat) / (ε * ε)) * ((2 ^ N : Nat) : Rat) =
        ((2 ^ N : Nat) : Rat) * ((20 : Rat) / (ε * ε)) := by grind only
    grind only
  obtain ⟨k0, hk0⟩ := sumFinRat_pigeonhole_le hM_pos_nat htot_pen
  have hpenDeg_nn : 0 ≤ penDeg k0 := by
    dsimp only [penDeg]; apply sumFinRat_nonneg; intro x; cases (sizeOk k0 && !degOk k0 x) <;> simp <;> grind only
  have hsizeOk_k0 : sizeOk k0 = true := by
    cases h : sizeOk k0
    · exfalso
      dsimp only [penSize] at hk0
      rw [h] at hk0; simp only [Bool.false_eq_true, ↓reduceIte] at hk0
      have hlt : (20 : Rat) / (ε * ε) < (64 : Rat) / (ε * ε) := by
        rw [rat_div_lt_iff hε2_pos]
        have hc : (64 : Rat) / (ε * ε) * (ε * ε) = 64 := rat_div_mul_cancel hε2_ne
        grind only
      grind only
    · rfl
  dsimp only [penSize] at hk0
  rw [hsizeOk_k0] at hk0; simp only [↓reduceIte, Rat.zero_add] at hk0
  let Y := Y_k k0
  let X_0 : Fin N → Bool := fun x => (!Y x) && degOk k0 x
  have hdisj : DisjointMask X_0 Y := by
    intro x hx; dsimp only [X_0] at hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx; exact hx.1
  have hsz_bounds : ((N : Rat) / 2 - ε * (N : Rat) / 4) ≤ ((maskCard Y : Nat) : Rat) ∧
      ((maskCard Y : Nat) : Rat) ≤ ((N : Rat) / 2 + ε * (N : Rat) / 4) := by
    dsimp only [sizeOk] at hsizeOk_k0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsizeOk_k0
    exact hsizeOk_k0
  have hY_ge_third : (N : Rat) / 3 ≤ ((maskCard Y : Nat) : Rat) := by
    have hm := rat_mul_le_mul_right hε_le (by grind only : (0 : Rat) ≤ (N : Rat) / 4)
    grind only
  have hY_le_7_12 : ((maskCard Y : Nat) : Rat) ≤ (7 : Rat) * (N : Rat) / 12 := by
    have hm := rat_mul_le_mul_right hε_le (by grind only : (0 : Rat) ≤ (N : Rat) / 4)
    grind only
  have hcover : (N : Rat) ≤ ((maskCard X_0 : Nat) : Rat) + ((maskCard Y : Nat) : Rat) + penDeg k0 := by
    rw [maskCard_toRat X_0, maskCard_toRat Y]
    dsimp only [penDeg]
    rw [← sumFinRat_add, ← sumFinRat_add]
    have hconstN : (N : Rat) = sumFinRat N (fun _ => (1 : Rat)) := by
      rw [sumFinRat_const]; grind only
    rw [hconstN]
    apply sumFinRat_le; intro x
    dsimp only [X_0, Y, Y_k]
    rw [hsizeOk_k0]; simp only [Bool.true_and]
    have hbool : ∀ b1 b2 : Bool,
        (1 : Rat) ≤ ((if (!b1 && b2) = true then 1 else 0) + if b1 = true then 1 else 0) +
          if (!b2) = true then 1 else 0 := by
      intro b1 b2; cases b1 <;> cases b2 <;> simp <;> grind only
    exact hbool (coinBit N k0 x) (degOk k0 x)
  have hX0_ge_quarter : (N : Rat) / 4 ≤ ((maskCard X_0 : Nat) : Rat) := by
    have h20_le : (20 : Rat) / (ε * ε) ≤ (N : Rat) / 8 := by grind only
    grind only
  have hX0_pos : 1 ≤ maskCard X_0 := by
    exact Classical.byContradiction fun h0 => by
      have hz : ((maskCard X_0 : Nat) : Rat) = 0 := by exact_mod_cast (by omega : maskCard X_0 = 0)
      grind only
  have hY_pos : 1 ≤ maskCard Y := by
    exact Classical.byContradiction fun h0 => by
      have hz : ((maskCard Y : Nat) : Rat) = 0 := by exact_mod_cast (by omega : maskCard Y = 0)
      grind only
  refine ⟨X_0, Y, hdisj, hX0_pos, hY_pos, hX0_ge_quarter, hY_ge_third, ?_⟩
  intro X' hsub hX'
  refine bipRedDensity_ge_of_minDeg G hY_pos ?_ hsub hX'
  intro x hx
  dsimp only [X_0, degOk] at hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  exact hx.2

/-! ## Section 3: Induced Submask Sum Bijection & Multi-Stage Blue Descent Engine -/

theorem sumFinNat_maskEmbed : ∀ {N : Nat} (S : Fin N → Bool) (f : Fin N → Nat),
    sumFinNat (maskCard S) (fun i => f (maskEmbed S i)) =
      sumFinNat N (fun x => if S x then f x else 0)
  | 0, S, f => by
    change sumFinNat 0 (fun i => f (maskEmbed S i)) = sumFinNat 0 (fun x => if S x then f x else 0)
    rfl
  | k + 1, S, f => by
    let S_init : Fin k → Bool := fun j => S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hcard := maskCard_succ S
    change maskCard S = maskCard S_init + (if S ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) at hcard
    cases hlast : S ⟨k, Nat.lt_succ_self k⟩
    · rw [hlast] at hcard; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard
      have hcast_sum : ∀ (m1 m2 : Nat) (hm : m1 = m2) (g : Fin m1 → Nat),
          sumFinNat m1 g = sumFinNat m2 (fun i => g ⟨i.val, by omega⟩) := by
        intro m1 m2 hm g; subst hm; rfl
      rw [hcast_sum (maskCard S) (maskCard S_init) hcard]
      have hcongr : sumFinNat (maskCard S_init) (fun i : Fin (maskCard S_init) =>
          f (maskEmbed S ⟨i.val, by omega⟩)) =
          sumFinNat (maskCard S_init) (fun i : Fin (maskCard S_init) =>
            f ⟨(maskEmbed S_init i).val, Nat.lt_succ_of_lt (maskEmbed S_init i).isLt⟩) := by
        apply sumFinNat_congr; intro i
        conv => lhs; arg 1; unfold maskEmbed
        dsimp only
        rw [wd_dite_true i.isLt]
      rw [hcongr, sumFinNat_maskEmbed S_init (fun u : Fin k => f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩)]
      simp only [sumFinNat, hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rfl
    · rw [hlast] at hcard; simp only [↓reduceIte] at hcard
      have hcast_sum : ∀ (m1 m2 : Nat) (hm : m1 = m2) (g : Fin m1 → Nat),
          sumFinNat m1 g = sumFinNat m2 (fun i => g ⟨i.val, by omega⟩) := by
        intro m1 m2 hm g; subst hm; rfl
      rw [hcast_sum (maskCard S) (maskCard S_init + 1) hcard]
      simp only [sumFinNat]
      have hinit : sumFinNat (maskCard S_init) (fun i : Fin (maskCard S_init) =>
          f (maskEmbed S ⟨i.val, by omega⟩)) =
          sumFinNat (maskCard S_init) (fun i : Fin (maskCard S_init) =>
            f ⟨(maskEmbed S_init i).val, Nat.lt_succ_of_lt (maskEmbed S_init i).isLt⟩) := by
        apply sumFinNat_congr; intro i
        conv => lhs; arg 1; unfold maskEmbed
        dsimp only
        rw [wd_dite_true i.isLt]
      have htop : f (maskEmbed S ⟨maskCard S_init, by omega⟩) = f ⟨k, Nat.lt_succ_self k⟩ := by
        conv => lhs; arg 1; unfold maskEmbed
        dsimp only
        have hnot : ¬ (maskCard S_init < maskCard S_init) := Nat.lt_irrefl _
        rw [wd_dite_false hnot]
      rw [hinit, htop, sumFinNat_maskEmbed S_init (fun u : Fin k => f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩),
          hlast]
      simp only [↓reduceIte]
      rfl

theorem induced_compl_deg_eq_blueNbrMask {N : Nat} (G : SimpleGraph N)
    (X_cur : Fin N → Bool) (v_idx : Fin (maskCard X_cur)) :
    maskCard (fun u => (G.induced X_cur).compl.adj v_idx u) =
      maskCard (blueNbrMask G X_cur (maskEmbed X_cur v_idx)) := by
  change sumFinNat (maskCard X_cur) (fun u => if (G.induced X_cur).compl.adj v_idx u then 1 else 0) =
    sumFinNat N (fun x => if blueNbrMask G X_cur (maskEmbed X_cur v_idx) x then 1 else 0)
  have h1 := sumFinNat_maskEmbed X_cur
    (fun x => if blueNbrMask G X_cur (maskEmbed X_cur v_idx) x then 1 else 0)
  have hcongr : sumFinNat (maskCard X_cur)
      (fun u => if (G.induced X_cur).compl.adj v_idx u then 1 else 0) =
      sumFinNat (maskCard X_cur)
      (fun u => if blueNbrMask G X_cur (maskEmbed X_cur v_idx) (maskEmbed X_cur u) then 1 else 0) := by
    apply sumFinNat_congr; intro u
    have hmem : X_cur (maskEmbed X_cur u) = true := maskEmbed_mem X_cur u
    unfold blueNbrMask SimpleGraph.compl SimpleGraph.induced; dsimp only
    rw [hmem]; simp only [Bool.true_and]
    by_cases huv : v_idx = u
    · subst huv; simp
    · have hne_emb : maskEmbed X_cur u ≠ maskEmbed X_cur v_idx := fun h =>
        huv (maskEmbed_inj X_cur _ _ h.symm)
      simp [huv, hne_emb]
  rw [hcongr, h1]
  apply sumFinNat_congr; intro x
  cases hXx : X_cur x
  · unfold blueNbrMask; rw [hXx]; simp
  · simp

private theorem geom_between_endpoints {A R C : Rat} (hA : 0 < A) (hR : 0 < R)
    {Δ m : Nat} (hm : m ≤ Δ) (h0 : C ≤ A) (hΔ : C ≤ A * R ^ Δ) :
    C ≤ A * R ^ m := by
  by_cases hR1 : 1 ≤ R
  · have hp : (1 : Rat) ^ m ≤ R ^ m := rat_pow_le_pow (by grind only) hR1 m
    rw [rat_one_pow] at hp
    have hm1 := rat_mul_le_mul_left hp (by grind only : 0 ≤ A)
    grind only
  · have hanti : R ^ Δ ≤ R ^ m := rat_pow_anti_exp (by grind only) (by grind only) hm
    have hm1 := rat_mul_le_mul_left hanti (by grind only : 0 ≤ A)
    exact Rat.le_trans hΔ hm1

theorem blue_descent_one_stage (c_d : KappaCert) {ν_d q_B : Rat}
    (hadm : AdmissiblePair c_d.lam ν_d)
    (hqB_pos : 0 < q_B) (hqB_lt : q_B < 1 - c_d.p) :
    ∃ C_stage : Rat, 1 ≤ C_stage ∧
      ∀ {N : Nat} (G : SimpleGraph N) (Δ : Nat) {X_start : Fin N → Bool} {i t_start : Nat} {L_0 : Rat},
        1 ≤ i → Δ < t_start →
        0 < L_0 →
        L_0 ≤ ((maskCard X_start : Nat) : Rat) →
        C_stage ≤ L_0 ^ (c_d.wn + c_d.wd) * c_d.lam ^ (c_d.wd * i) *
          (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_start →
        C_stage ≤ (L_0 * q_B ^ Δ) ^ (c_d.wn + c_d.wd) * c_d.lam ^ (c_d.wd * i) *
          (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ (t_start - Δ) →
        HasCliqueIn G X_start i ∨ HasCliqueIn G.compl X_start t_start ∨
        ∃ X_end : Fin N → Bool,
          SubMask X_end X_start ∧
          L_0 * q_B ^ Δ ≤ ((maskCard X_end : Nat) : Rat) ∧
          (HasCliqueIn G.compl X_end (t_start - Δ) → HasCliqueIn G.compl X_start t_start) := by
  obtain ⟨p_d', C1_d, hp'0, hp'1, hC1_ge, hCor⟩ := corollary_4_3_pair_bound c_d hadm
  obtain ⟨hlam0, hlam1, hν0, hν1, _, _, _⟩ := hadm
  have hmu0 : 0 < c_d.mu := c_d.h_param.2.2.1
  have hmu1 : c_d.mu < 1 := c_d.h_param.2.2.2.1
  have hlam_nn : 0 ≤ c_d.lam := rat_le_of_lt hlam0
  have hν_nn : 0 ≤ ν_d := rat_le_of_lt hν0
  have hmu_nn : 0 ≤ c_d.mu := rat_le_of_lt hmu0
  have hwn1 : 1 ≤ c_d.wn := c_d.h_nat.1
  have hwd1 : 1 ≤ c_d.wd := c_d.h_nat.2.1
  have hgap_pos : 0 < 1 - c_d.p - q_B := by grind only
  let X_min : Rat := 2 + 1 / (1 - c_d.p - q_B)
  have hXmin_ge2 : 2 ≤ X_min := by
    dsimp only [X_min]
    have := rat_div_pos (by grind only : (0 : Rat) < 1) hgap_pos
    grind only
  let C_stage : Rat := C1_d + X_min ^ (c_d.wn + c_d.wd)
  have hC1_ge1 : 1 ≤ C1_d := by
    have hp := rat_pow_le_pow (by grind only) (by grind only : (1 : Rat) ≤ 3) (c_d.wn + c_d.wd)
    rw [rat_one_pow] at hp; exact Rat.le_trans hp hC1_ge
  have hCst_ge1 : 1 ≤ C_stage := by
    dsimp only [C_stage]
    have := rat_pow_nonneg (by grind only : 0 ≤ X_min) (c_d.wn + c_d.wd)
    grind only
  refine ⟨C_stage, hCst_ge1, ?_⟩
  have hloop : ∀ {N : Nat} (G : SimpleGraph N) (Δ : Nat) {X_cur : Fin N → Bool} {i t_cur : Nat} {L_cur : Rat},
      1 ≤ i → Δ < t_cur → 0 < L_cur →
      L_cur ≤ ((maskCard X_cur : Nat) : Rat) →
      (∀ m : Nat, m ≤ Δ →
        C_stage ≤ (L_cur * q_B ^ m) ^ (c_d.wn + c_d.wd) * c_d.lam ^ (c_d.wd * i) *
          (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ (t_cur - m)) →
      HasCliqueIn G X_cur i ∨ HasCliqueIn G.compl X_cur t_cur ∨
      ∃ X_end : Fin N → Bool,
        SubMask X_end X_cur ∧
        L_cur * q_B ^ Δ ≤ ((maskCard X_end : Nat) : Rat) ∧
        (HasCliqueIn G.compl X_end (t_cur - Δ) → HasCliqueIn G.compl X_cur t_cur) := by
    intro N G Δ
    induction Δ with
    | zero =>
      intro X_cur i t_cur L_cur _ _ _ hL _
      rw [Rat.pow_zero, Rat.mul_one, Nat.sub_zero]
      exact Or.inr (Or.inr ⟨X_cur, fun _ h => h, hL, id⟩)
    | succ Δ' ih =>
      intro X_cur i t_cur L_cur hi ht hL_pos hL hall
      have h0 := hall 0 (Nat.zero_le _)
      rw [Rat.pow_zero, Rat.mul_one, Nat.sub_zero] at h0
      have hfac_le1 : c_d.lam ^ (c_d.wd * i) * (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur ≤ 1 := by
        have h1 : c_d.lam ^ (c_d.wd * i) ≤ 1 := rat_pow_le_one hlam_nn (rat_le_of_lt hlam1) _
        have h2a : ν_d ^ c_d.wd ≤ 1 := rat_pow_le_one hν_nn (rat_le_of_lt hν1) _
        have h2b : c_d.mu ^ c_d.wn ≤ 1 := rat_pow_le_one hmu_nn (rat_le_of_lt hmu1) _
        have h2 : (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur ≤ 1 :=
          rat_pow_le_one (Rat.mul_nonneg (rat_pow_nonneg hν_nn _) (rat_pow_nonneg hmu_nn _))
            (by have hm := rat_mul_le_mul h2a h2b (rat_pow_nonneg hν_nn _) (by grind only); grind only) _
        have hm := rat_mul_le_mul h1 h2 (rat_pow_nonneg hlam_nn _) (by grind only)
        grind only
      have hL_pow_ge : X_min ^ (c_d.wn + c_d.wd) ≤ L_cur ^ (c_d.wn + c_d.wd) := by
        have hm := rat_mul_le_mul_left hfac_le1 (rat_pow_nonneg (rat_le_of_lt hL_pos) (c_d.wn + c_d.wd))
        have hassoc : L_cur ^ (c_d.wn + c_d.wd) *
            (c_d.lam ^ (c_d.wd * i) * (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur) =
            L_cur ^ (c_d.wn + c_d.wd) * c_d.lam ^ (c_d.wd * i) *
              (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur := by grind only
        rw [hassoc] at hm
        dsimp only [C_stage] at h0
        grind only
      have hL_ge_Xmin : X_min ≤ L_cur :=
        rat_le_of_pow_le_pow (by grind only) (rat_le_of_lt hL_pos) (by omega) hL_pow_ge
      have hcard_ge2 : 2 ≤ maskCard X_cur := by
        exact Classical.byContradiction fun hlt => by
          have hle1 : ((maskCard X_cur : Nat) : Rat) ≤ 1 := by exact_mod_cast (by omega : maskCard X_cur ≤ 1)
          grind only
      let GX := G.induced X_cur
      by_cases hdens : p_d' ≤ graphRedDensity GX
      · have hN_pow : L_cur ^ (c_d.wn + c_d.wd) ≤ ((maskCard X_cur : Nat) : Rat) ^ (c_d.wn + c_d.wd) :=
          rat_pow_le_pow (rat_le_of_lt hL_pos) hL _
        have hcor_sz : C1_d ≤ ((maskCard X_cur : Nat) : Rat) ^ (c_d.wn + c_d.wd) *
            c_d.lam ^ (c_d.wd * i) * (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur := by
          have hfac_nn : 0 ≤ c_d.lam ^ (c_d.wd * i) * (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur :=
            Rat.mul_nonneg (rat_pow_nonneg hlam_nn (c_d.wd * i))
              (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg hν_nn c_d.wd) (rat_pow_nonneg hmu_nn c_d.wn)) t_cur)
          have hm := rat_mul_le_mul_right hN_pow hfac_nn
          have ha1 : (L_cur ^ (c_d.wn + c_d.wd)) *
              (c_d.lam ^ (c_d.wd * i) * (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur) =
              L_cur ^ (c_d.wn + c_d.wd) * c_d.lam ^ (c_d.wd * i) *
                (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur := by grind only
          have ha2 : (((maskCard X_cur : Nat) : Rat) ^ (c_d.wn + c_d.wd)) *
              (c_d.lam ^ (c_d.wd * i) * (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur) =
              ((maskCard X_cur : Nat) : Rat) ^ (c_d.wn + c_d.wd) * c_d.lam ^ (c_d.wd * i) *
                (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ t_cur := by grind only
          rw [ha1, ha2] at hm
          dsimp only [C_stage] at h0
          have hxnn := rat_pow_nonneg (by grind only : 0 ≤ X_min) (c_d.wn + c_d.wd)
          grind only
        cases hCor (maskCard X_cur) i t_cur hi (by omega) hcor_sz GX hdens with
        | inl hR => exact Or.inl (hasCliqueIn_of_induced G X_cur hR)
        | inr hB => exact Or.inr (Or.inl (hasCliqueIn_compl_induced G X_cur hB))
      · have hsum_d := graphRedDensity_add_compl hcard_ge2 GX
        have hblue_dens : 1 - p_d' ≤ graphRedDensity GX.compl := by grind only
        obtain ⟨v_idx, hv_deg⟩ := exists_vertex_redDeg_ge hcard_ge2 GX.compl hblue_dens
        let v := maskEmbed X_cur v_idx
        have hv_mem : X_cur v = true := maskEmbed_mem X_cur v_idx
        let X_next := blueNbrMask G X_cur v
        have hXn_sub : SubMask X_next X_cur := fun x hx => by
          dsimp only [X_next, blueNbrMask] at hx; simp only [Bool.and_eq_true] at hx; exact hx.1.1
        have hdeg_eq := induced_compl_deg_eq_blueNbrMask G X_cur v_idx
        rw [hdeg_eq] at hv_deg
        change (1 - p_d') * (((maskCard X_cur - 1 : Nat) : Rat)) ≤ ((maskCard X_next : Nat) : Rat) at hv_deg
        have hcard_sub1 : (((maskCard X_cur - 1 : Nat) : Rat)) = ((maskCard X_cur : Nat) : Rat) - 1 := by
          have hn1 : (maskCard X_cur - 1) + 1 = maskCard X_cur := by omega
          have hc : (((maskCard X_cur - 1 : Nat) : Rat)) + 1 = ((maskCard X_cur : Nat) : Rat) := by exact_mod_cast hn1
          grind only
        rw [hcard_sub1] at hv_deg
        have hL_next : L_cur * q_B ≤ ((maskCard X_next : Nat) : Rat) := by
          have h1 : 1 / (1 - c_d.p - q_B) ≤ ((maskCard X_cur : Nat) : Rat) := by
            dsimp only [X_min] at hL_ge_Xmin; grind only
          have h2 : 1 ≤ ((maskCard X_cur : Nat) : Rat) * (1 - c_d.p - q_B) := by
            have hm := (rat_div_le_iff hgap_pos).mp h1
            grind only
          have hcp_le : 1 - c_d.p ≤ 1 - p_d' := by grind only
          have hm_cp := rat_mul_le_mul_right hcp_le (by grind only : (0 : Rat) ≤ ((maskCard X_cur : Nat) : Rat) - 1)
          have hcp_le1 : 1 - c_d.p ≤ 1 := by have := c_d.p_star_pos; unfold KappaCert.p_star at this; grind only
          have hqB_card : ((maskCard X_cur : Nat) : Rat) * q_B ≤ (1 - c_d.p) * (((maskCard X_cur : Nat) : Rat) - 1) := by
            grind only
          have hm_L := rat_mul_le_mul_right hL (by grind only : 0 ≤ q_B)
          grind only
        have hall_next : ∀ m : Nat, m ≤ Δ' →
            C_stage ≤ ((L_cur * q_B) * q_B ^ m) ^ (c_d.wn + c_d.wd) * c_d.lam ^ (c_d.wd * i) *
              (ν_d ^ c_d.wd * c_d.mu ^ c_d.wn) ^ ((t_cur - 1) - m) := by
          intro m hm
          have hm1 := hall (m + 1) (by omega)
          have hpow_m : L_cur * q_B ^ (m + 1) = (L_cur * q_B) * q_B ^ m := by
            rw [Rat.pow_succ]; grind only
          have hsub_m : t_cur - (m + 1) = (t_cur - 1) - m := by omega
          rw [hpow_m, hsub_m] at hm1
          exact hm1
        cases ih (X_cur := X_next) (i := i) (t_cur := t_cur - 1) (L_cur := L_cur * q_B)
            hi (by omega) (Rat.mul_pos hL_pos hqB_pos) hL_next hall_next with
        | inl hR => exact Or.inl (hasCliqueIn_mono hXn_sub hR)
        | inr hrest =>
          have hext_v : ∀ {t0 : Nat}, HasCliqueIn G.compl X_next t0 → HasCliqueIn G.compl X_cur (t0 + 1) := by
            intro t0 hcl
            refine hasCliqueIn_extend_pivot hXn_sub hv_mem ?_ hcl
            intro u hu
            dsimp only [X_next, blueNbrMask] at hu
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
            have hne : v ≠ u := fun h => hu.1.2 h.symm
            unfold SimpleGraph.compl; dsimp only
            simp [hne, hu.2]
          cases hrest with
          | inl hB =>
            right; left
            have ht1 : (t_cur - 1) + 1 = t_cur := by omega
            rw [← ht1]; exact hext_v hB
          | inr hex =>
            obtain ⟨X_end, hsub_end, hL_end, hcont⟩ := hex
            right; right
            have hpow_s : L_cur * q_B ^ (Δ' + 1) = (L_cur * q_B) * q_B ^ Δ' := by
              rw [Rat.pow_succ]; grind only
            have hsub_s : t_cur - (Δ' + 1) = (t_cur - 1) - Δ' := by omega
            refine ⟨X_end, fun x hx => hXn_sub x (hsub_end x hx), ?_, ?_⟩
            · rw [hpow_s]; exact hL_end
            · intro hcl_end
              rw [hsub_s] at hcl_end
              have hcl1 := hext_v (hcont hcl_end)
              have ht1 : (t_cur - 1) + 1 = t_cur := by omega
              rw [ht1] at hcl1; exact hcl1
  intro N G Δ X_start i t_start L_0 hi ht hL0_pos hL0 h_start h_end
  refine hloop G Δ hi ht hL0_pos hL0 ?_
  intro m hm
  let B_j := ν_d ^ c_d.wd * c_d.mu ^ c_d.wn
  have hBj_pos : 0 < B_j := Rat.mul_pos (rat_pow_pos hν0 c_d.wd) (rat_pow_pos hmu0 c_d.wn)
  have hBj_ne : B_j ≠ 0 := by grind only
  let A_0 := L_0 ^ (c_d.wn + c_d.wd) * c_d.lam ^ (c_d.wd * i) * B_j ^ t_start
  let R_step := q_B ^ (c_d.wn + c_d.wd) / B_j
  have hA0_pos : 0 < A_0 :=
    Rat.mul_pos (Rat.mul_pos (rat_pow_pos hL0_pos _) (rat_pow_pos hlam0 _)) (rat_pow_pos hBj_pos _)
  have hR_pos : 0 < R_step := rat_div_pos (rat_pow_pos hqB_pos _) hBj_pos
  have hrew : ∀ s : Nat, s ≤ Δ →
      (L_0 * q_B ^ s) ^ (c_d.wn + c_d.wd) * c_d.lam ^ (c_d.wd * i) * B_j ^ (t_start - s) =
        A_0 * R_step ^ s := by
    intro s hs
    dsimp only [A_0, R_step]
    have hts : (t_start - s) + s = t_start := by omega
    have hBj_sp : B_j ^ t_start = B_j ^ (t_start - s) * B_j ^ s := by
      conv => lhs; rw [← hts]
      exact rat_pow_add B_j (t_start - s) s
    rw [rat_mul_pow L_0 (q_B ^ s) (c_d.wn + c_d.wd),
        ← rat_pow_mul q_B s (c_d.wn + c_d.wd), Nat.mul_comm s (c_d.wn + c_d.wd),
        rat_pow_mul q_B (c_d.wn + c_d.wd) s,
        rat_div_pow (q_B ^ (c_d.wn + c_d.wd)) B_j hBj_ne s,
        hBj_sp]
    have hBjs_ne : B_j ^ s ≠ 0 := rat_pow_ne_zero hBj_ne s
    grind only
  change C_stage ≤ A_0 at h_start
  rw [hrew Δ (Nat.le_refl Δ)] at h_end
  rw [hrew m hm]
  exact geom_between_endpoints hA0_pos hR_pos hm h_start h_end

/-! ## Section 4: Universal `K_st = 25` Discrete Schedule Combinators -/

def stepAt25 (k j : Nat) : Nat := (k * j) / 25
def stageSteps25 (k j : Nat) : Nat := stepAt25 (k + 1) j - stepAt25 k j

private theorem stepAt25_mono {k j : Nat} : stepAt25 k j ≤ stepAt25 (k + 1) j := by
  unfold stepAt25
  have h1 : k * j ≤ (k + 1) * j := Nat.mul_le_mul_right j (Nat.le_succ k)
  omega

private theorem stepAt25_lt_j {k j : Nat} (hk : k ≤ 24) (hj : 1 ≤ j) : stepAt25 k j < j := by
  unfold stepAt25
  have h1 : k * j ≤ 24 * j := Nat.mul_le_mul_right j hk
  omega

private theorem stageSteps25_lt_rem {k j : Nat} (hk : k + 1 ≤ 24) (hj : 1 ≤ j) :
    stageSteps25 k j < j - stepAt25 k j := by
  unfold stageSteps25
  have h1 := stepAt25_mono (k := k) (j := j)
  have h2 := stepAt25_lt_j hk hj
  omega

private theorem stageSteps25_mul25_le {k j : Nat} : 25 * stageSteps25 k j ≤ j + 24 := by
  unfold stageSteps25 stepAt25
  have h1 : (k + 1) * j = k * j + j := Nat.succ_mul k j
  omega

private theorem rem25_mul25_le {k j : Nat} (hk : k ≤ 25) :
    25 * (j - stepAt25 k j) ≤ (25 - k) * j + 24 := by
  unfold stepAt25
  have h1 : (25 - k) * j + k * j = 25 * j := by
    rw [← Nat.add_mul]
    have h2 : 25 - k + k = 25 := by omega
    rw [h2]
  omega

private theorem rat_le_of_pow25_le {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 25 ≤ b ^ 25) :
    a ≤ b :=
  rat_le_of_pow_le_pow ha hb (by decide : 1 ≤ 25) h

theorem sym_cone_two_color_split
    (cR cB : KappaCert) {ν_in s p_split : Rat}
    (hadmR : AdmissiblePair cR.lam ν_in)
    (hadmB : AdmissiblePair cB.lam ν_in)
    (hs0 : 0 < s) (hs1 : s < 1)
    (hpR : cR.p ≤ p_split) (hpB : cB.p ≤ 1 - p_split)
    {an ad bn bd : Nat} (hΔ : an * bd < bn * ad)
    (hRa : (s ^ (cR.wn + cR.wd)) ^ an * (s ^ (cR.wn + cR.wd)) ^ ad ≤
           (cR.lam ^ cR.wd) ^ an * (ν_in ^ cR.wd * cR.mu ^ cR.wn) ^ ad)
    (hRb : (s ^ (cR.wn + cR.wd)) ^ bn * (s ^ (cR.wn + cR.wd)) ^ bd ≤
           (cR.lam ^ cR.wd) ^ bn * (ν_in ^ cR.wd * cR.mu ^ cR.wn) ^ bd)
    (hBa : (s ^ (cB.wn + cB.wd)) ^ an * (s ^ (cB.wn + cB.wd)) ^ ad ≤
           (ν_in ^ cB.wd * cB.mu ^ cB.wn) ^ an * (cB.lam ^ cB.wd) ^ ad)
    (hBb : (s ^ (cB.wn + cB.wd)) ^ bn * (s ^ (cB.wn + cB.wd)) ^ bd ≤
           (ν_in ^ cB.wd * cB.mu ^ cB.wn) ^ bn * (cB.lam ^ cB.wd) ^ bd) :
    ∃ C_cone : Rat, 1 ≤ C_cone ∧
      ∀ (N i j : Nat), 1 ≤ i → 1 ≤ j →
        an * j ≤ ad * i → bd * i ≤ bn * j →
        C_cone ≤ (N : Rat) * s ^ i * s ^ j →
        ∀ G : SimpleGraph N, HasClique G i ∨ HasClique G.compl j := by
  obtain ⟨pR', C1R, _, hpR'_lt, hC1R_ge, hCorR⟩ := corollary_4_3_pair_bound cR hadmR
  obtain ⟨pB', C1B, _, hpB'_lt, hC1B_ge, hCorB⟩ := corollary_4_3_pair_bound cB hadmB
  obtain ⟨hlamR0, _, hν0, _, _, _, _⟩ := hadmR
  obtain ⟨hlamB0, _, _, _, _, _, _⟩ := hadmB
  have hmuR0 : 0 < cR.mu := cR.h_param.2.2.1
  have hmuB0 : 0 < cB.mu := cB.h_param.2.2.1
  have hs_nn : 0 ≤ s := rat_le_of_lt hs0
  let C_cone : Rat := 2 + C1R + C1B
  have hC1R_1 : 1 ≤ C1R := by
    have hp := rat_pow_le_pow (by grind only) (by grind only : (1 : Rat) ≤ 3) (cR.wn + cR.wd)
    rw [rat_one_pow] at hp; exact Rat.le_trans hp hC1R_ge
  have hC1B_1 : 1 ≤ C1B := by
    have hp := rat_pow_le_pow (by grind only) (by grind only : (1 : Rat) ≤ 3) (cB.wn + cB.wd)
    rw [rat_one_pow] at hp; exact Rat.le_trans hp hC1B_ge
  refine ⟨C_cone, by dsimp only [C_cone]; grind only, ?_⟩
  intro N i j hi hj hlo hhi hN G
  have hN_ge2 : 2 ≤ N := by
    exact Classical.byContradiction fun hlt => by
      have hle1 : (N : Rat) ≤ 1 := by exact_mod_cast (by omega : N ≤ 1)
      have hs_i : s ^ i ≤ 1 := rat_pow_le_one hs_nn (rat_le_of_lt hs1) i
      have hs_j : s ^ j ≤ 1 := rat_pow_le_one hs_nn (rat_le_of_lt hs1) j
      have hm1 := rat_mul_le_mul hle1 hs_i (nat_cast_nonneg N) (by grind only)
      have hm2 := rat_mul_le_mul hm1 hs_j
        (Rat.mul_nonneg (nat_cast_nonneg N) (rat_pow_nonneg hs_nn i)) (by grind only)
      dsimp only [C_cone] at hN; grind only
  by_cases hdR : p_split ≤ graphRedDensity G
  · have hdensR : pR' ≤ graphRedDensity G := by grind only
    let wsum := cR.wn + cR.wd
    have hC1R_le : C1R ≤ C_cone ^ wsum := by
      have hCc1 : (1 : Rat) ≤ C_cone := by dsimp only [C_cone]; grind only
      have hw1 : 1 ≤ wsum := by have := cR.h_nat.1; omega
      have hp : C_cone ^ 1 ≤ C_cone ^ wsum := by
        have hsub : wsum = 1 + (wsum - 1) := by omega
        rw [hsub, rat_pow_add, rat_pow_one_eq]
        have hp2 : (1 : Rat) ^ (wsum - 1) ≤ C_cone ^ (wsum - 1) := rat_pow_le_pow (by grind only) hCc1 _
        rw [rat_one_pow] at hp2
        have hm := rat_mul_le_mul_left hp2 (by grind only : 0 ≤ C_cone)
        grind only
      rw [rat_pow_one_eq] at hp
      dsimp only [C_cone] at hp ⊢; grind only
    have hpN := Rat.le_trans hC1R_le (rat_pow_le_pow (by dsimp only [C_cone]; grind only) hN wsum)
    rw [rat_mul_pow, rat_mul_pow,
        ← rat_pow_mul s i wsum, Nat.mul_comm i wsum, rat_pow_mul s wsum i,
        ← rat_pow_mul s j wsum, Nat.mul_comm j wsum, rat_pow_mul s wsum j] at hpN
    have hcone := rat_pow_cone_le
      (rat_pow_pos hs0 wsum) (rat_pow_pos hs0 wsum)
      (rat_pow_pos hlamR0 cR.wd) (Rat.mul_pos (rat_pow_pos hν0 cR.wd) (rat_pow_pos hmuR0 cR.wn))
      hΔ hRa hRb hlo hhi
    have hm := rat_mul_le_mul_left hcone (rat_pow_nonneg (nat_cast_nonneg N) wsum)
    have ha1 : ((N : Rat) ^ wsum) * ((s ^ wsum) ^ i * (s ^ wsum) ^ j) =
        (N : Rat) ^ wsum * (s ^ wsum) ^ i * (s ^ wsum) ^ j := by grind only
    have ha2 : ((N : Rat) ^ wsum) * ((cR.lam ^ cR.wd) ^ i * (ν_in ^ cR.wd * cR.mu ^ cR.wn) ^ j) =
        (N : Rat) ^ wsum * cR.lam ^ (cR.wd * i) * (ν_in ^ cR.wd * cR.mu ^ cR.wn) ^ j := by
      rw [← rat_pow_mul cR.lam cR.wd i]; grind only
    rw [ha1, ha2] at hm
    exact hCorR N i j hi hj (Rat.le_trans hpN hm) G hdensR
  · have hsum_d := graphRedDensity_add_compl hN_ge2 G
    have hdensB : pB' ≤ graphRedDensity G.compl := by grind only
    let wsum := cB.wn + cB.wd
    have hC1B_le : C1B ≤ C_cone ^ wsum := by
      have hCc1 : (1 : Rat) ≤ C_cone := by dsimp only [C_cone]; grind only
      have hw1 : 1 ≤ wsum := by have := cB.h_nat.1; omega
      have hp : C_cone ^ 1 ≤ C_cone ^ wsum := by
        have hsub : wsum = 1 + (wsum - 1) := by omega
        rw [hsub, rat_pow_add, rat_pow_one_eq]
        have hp2 : (1 : Rat) ^ (wsum - 1) ≤ C_cone ^ (wsum - 1) := rat_pow_le_pow (by grind only) hCc1 _
        rw [rat_one_pow] at hp2
        have hm := rat_mul_le_mul_left hp2 (by grind only : 0 ≤ C_cone)
        grind only
      rw [rat_pow_one_eq] at hp
      dsimp only [C_cone] at hp ⊢; grind only
    have hpN := Rat.le_trans hC1B_le (rat_pow_le_pow (by dsimp only [C_cone]; grind only) hN wsum)
    rw [rat_mul_pow, rat_mul_pow,
        ← rat_pow_mul s i wsum, Nat.mul_comm i wsum, rat_pow_mul s wsum i,
        ← rat_pow_mul s j wsum, Nat.mul_comm j wsum, rat_pow_mul s wsum j] at hpN
    have hcone := rat_pow_cone_le
      (rat_pow_pos hs0 wsum) (rat_pow_pos hs0 wsum)
      (Rat.mul_pos (rat_pow_pos hν0 cB.wd) (rat_pow_pos hmuB0 cB.wn)) (rat_pow_pos hlamB0 cB.wd)
      hΔ hBa hBb hlo hhi
    have hm := rat_mul_le_mul_left hcone (rat_pow_nonneg (nat_cast_nonneg N) wsum)
    have ha1 : ((N : Rat) ^ wsum) * ((s ^ wsum) ^ i * (s ^ wsum) ^ j) =
        (N : Rat) ^ wsum * (s ^ wsum) ^ i * (s ^ wsum) ^ j := by grind only
    have ha2 : ((N : Rat) ^ wsum) * ((ν_in ^ cB.wd * cB.mu ^ cB.wn) ^ i * (cB.lam ^ cB.wd) ^ j) =
        (N : Rat) ^ wsum * cB.lam ^ (cB.wd * j) * (ν_in ^ cB.wd * cB.mu ^ cB.wn) ^ i := by
      rw [← rat_pow_mul cB.lam cB.wd j]; grind only
    rw [ha1, ha2] at hm
    cases hCorB N j i hj hi (Rat.le_trans hpN hm) G.compl hdensB with
    | inl hB => exact Or.inr hB
    | inr hR => exact Or.inl (hasClique_compl_compl hR)

inductive ConeSchedule (σ τ ν_p : Rat) (an ad bn bd : Nat) : Nat → Rat → Type where
  | finish
      {k : Nat} {qB_prod : Rat}
      (c_e : KappaCert) (r_qB r_mu_e : Rat)
      (hk_lt : k ≤ 24)
      (hp_eq : c_e.p = (73 : Rat) / 100)
      (hlam_le : c_e.lam ≤ ν_p)
      (hrq0 : 0 < r_qB) (hrm0 : 0 < r_mu_e)
      (hrq : r_qB ^ 25 ≤ qB_prod)
      (hrm : r_mu_e ^ 25 ≤ c_e.mu ^ (25 - k))
      (h_ea : (σ ^ (c_e.wn + c_e.wd)) ^ an * (τ ^ (c_e.wn + c_e.wd)) ^ ad ≤
              (c_e.lam ^ c_e.wd) ^ an * (r_qB ^ c_e.wn * r_mu_e ^ c_e.wn * ν_p ^ c_e.wd) ^ ad)
      (h_eb : (σ ^ (c_e.wn + c_e.wd)) ^ bn * (τ ^ (c_e.wn + c_e.wd)) ^ bd ≤
              (c_e.lam ^ c_e.wd) ^ bn * (r_qB ^ c_e.wn * r_mu_e ^ c_e.wn * ν_p ^ c_e.wd) ^ bd) :
      ConeSchedule σ τ ν_p an ad bn bd k qB_prod
  | step
      {k : Nat} {qB_prod : Rat}
      (c_d : KappaCert) (qB r_qB0 r_qB1 r_j0 r_j1 : Rat)
      (hk_lt : k + 1 ≤ 24)
      (hlam_le : c_d.lam ≤ ν_p)
      (hqB_pos : 0 < qB) (hqB_lt : qB < 1 - c_d.p)
      (hr0_pos : 0 < r_qB0) (hr1_pos : 0 < r_qB1)
      (hj0_pos : 0 < r_j0) (hj1_pos : 0 < r_j1)
      (hr0 : r_qB0 ^ 25 ≤ qB_prod)
      (hr1 : r_qB1 ^ 25 ≤ qB_prod * qB)
      (hj0 : r_j0 ^ 25 ≤ (ν_p ^ c_d.wd * c_d.mu ^ c_d.wn) ^ (25 - k))
      (hj1 : r_j1 ^ 25 ≤ (ν_p ^ c_d.wd * c_d.mu ^ c_d.wn) ^ (25 - (k + 1)))
      (h_0a : (σ ^ (c_d.wn + c_d.wd)) ^ an * (τ ^ (c_d.wn + c_d.wd)) ^ ad ≤
              (c_d.lam ^ c_d.wd) ^ an * (r_qB0 ^ (c_d.wn + c_d.wd) * r_j0) ^ ad)
      (h_0b : (σ ^ (c_d.wn + c_d.wd)) ^ bn * (τ ^ (c_d.wn + c_d.wd)) ^ bd ≤
              (c_d.lam ^ c_d.wd) ^ bn * (r_qB0 ^ (c_d.wn + c_d.wd) * r_j0) ^ bd)
      (h_1a : (σ ^ (c_d.wn + c_d.wd)) ^ an * (τ ^ (c_d.wn + c_d.wd)) ^ ad ≤
              (c_d.lam ^ c_d.wd) ^ an * (r_qB1 ^ (c_d.wn + c_d.wd) * r_j1) ^ ad)
      (h_1b : (σ ^ (c_d.wn + c_d.wd)) ^ bn * (τ ^ (c_d.wn + c_d.wd)) ^ bd ≤
              (c_d.lam ^ c_d.wd) ^ bn * (r_qB1 ^ (c_d.wn + c_d.wd) * r_j1) ^ bd)
      (rest : ConeSchedule σ τ ν_p an ad bn bd (k + 1) (qB_prod * qB)) :
      ConeSchedule σ τ ν_p an ad bn bd k qB_prod

private theorem admissible_mono_left {σ1 σ2 τ : Rat} (h0 : 0 < σ1) (hle : σ1 ≤ σ2)
    (hadm : AdmissiblePair σ2 τ) : AdmissiblePair σ1 τ := by
  obtain ⟨_, hσ2_1, hτ0, hτ1, C, hC1, hRam⟩ := hadm
  refine ⟨h0, by grind only, hτ0, hτ1, C, hC1, ?_⟩
  intro N i j hi hj hN G
  have hp : σ1 ^ i ≤ σ2 ^ i := rat_pow_le_pow (rat_le_of_lt h0) hle i
  have hm1 := rat_mul_le_mul_left hp (nat_cast_nonneg N)
  have hm2 := rat_mul_le_mul_right hm1 (rat_pow_nonneg (rat_le_of_lt hτ0) j)
  exact hRam N i j hi hj (Rat.le_trans hN hm2) G

private theorem rat_exists_pow_ge_const {C : Rat} (hC : 1 ≤ C) {d : Nat} (hd : 1 ≤ d) :
    ∃ K : Rat, 1 ≤ K ∧ C ≤ K ^ d := by
  refine ⟨C, hC, ?_⟩
  have hsub : d = 1 + (d - 1) := by omega
  conv => rhs; rw [hsub, rat_pow_add, rat_pow_one_eq]
  have hp : (1 : Rat) ^ (d - 1) ≤ C ^ (d - 1) := rat_pow_le_pow (by grind only) hC (d - 1)
  rw [rat_one_pow] at hp
  have hm := rat_mul_le_mul_left hp (by grind only : 0 ≤ C)
  grind only

theorem coneSchedule_sound {σ τ ν_p : Rat}
    (hσ0 : 0 < σ) (hτ0 : 0 < τ) (hadm_sym : AdmissiblePair ν_p ν_p)
    {an ad bn bd : Nat} (hΔ : an * bd < bn * ad)
    {k : Nat} {qB_prod : Rat} (hqB_prod_pos : 0 < qB_prod)
    (sched : ConeSchedule σ τ ν_p an ad bn bd k qB_prod) :
    ∀ {A_k : Rat}, 0 < A_k → A_k ≤ 1 →
      ∃ C_req : Rat, 1 ≤ C_req ∧
        ∀ {N i j : Nat} (G : SimpleGraph N) (X_k Y : Fin N → Bool) {L_k : Rat},
          1 ≤ i → 1 ≤ j →
          an * j ≤ ad * i → bd * i ≤ bn * j →
          DisjointMask X_k Y →
          1 ≤ maskCard Y →
          (N : Rat) / 3 ≤ ((maskCard Y : Nat) : Rat) →
          (∀ X' : Fin N → Bool, SubMask X' X_k → 1 ≤ maskCard X' →
            ((73 : Rat) / 100) ≤ bipRedDensity G X' Y) →
          0 < L_k → L_k ≤ ((maskCard X_k : Nat) : Rat) →
          A_k * (N : Rat) ^ 25 * qB_prod ^ j ≤ L_k ^ 25 →
          (HasCliqueIn G.compl X_k (j - stepAt25 k j) → HasClique G.compl j) →
          C_req ≤ (N : Rat) * σ ^ i * τ ^ j →
          HasClique G i ∨ HasClique G.compl j := by
  have hσ_nn : 0 ≤ σ := rat_le_of_lt hσ0
  have hτ_nn : 0 ≤ τ := rat_le_of_lt hτ0
  induction sched with
  | @finish k qB_prod c_e r_qB r_mu_e hk_lt hp_eq hlam_le hrq0 hrm0 hrq hrm h_ea h_eb =>
    intro A_k hAk_pos _hAk_le1
    obtain ⟨hν0, hν1, _, _, C_page0, hCp1, hRam_p⟩ := hadm_sym
    obtain ⟨p_e', D_wd, hp_e'0, hp_e'1, hD1, hThm32⟩ := theorem_3_2_weighted_induction c_e
    have hν_nn : 0 ≤ ν_p := rat_le_of_lt hν0
    have hlam0 : 0 < c_e.lam := c_e.h_param.2.2.2.2.1
    have hmu0 : 0 < c_e.mu := c_e.h_param.2.2.1
    have hmu1 : c_e.mu < 1 := c_e.h_param.2.2.2.1
    have hlam_nn : 0 ≤ c_e.lam := rat_le_of_lt hlam0
    have hmu_nn : 0 ≤ c_e.mu := rat_le_of_lt hmu0
    have hrq_nn : 0 ≤ r_qB := rat_le_of_lt hrq0
    have hrm_nn : 0 ≤ r_mu_e := rat_le_of_lt hrm0
    have hAk_nn : 0 ≤ A_k := rat_le_of_lt hAk_pos
    have hD_nn : 0 ≤ D_wd := rat_nonneg_of_ge_one hD1
    have hCp0_nn : 0 ≤ C_page0 := rat_nonneg_of_ge_one hCp1
    have hwn1 : 1 ≤ c_e.wn := c_e.h_nat.1
    have hwd1 : 1 ≤ c_e.wd := c_e.h_nat.2.1
    let wsum := c_e.wn + c_e.wd
    let denom_const : Rat := A_k ^ c_e.wn * (((1 : Rat) / 3) ^ (25 * c_e.wd)) * ((c_e.mu ^ 24) ^ c_e.wn)
    have hden_pos : 0 < denom_const :=
      Rat.mul_pos (Rat.mul_pos (rat_pow_pos hAk_pos _) (rat_pow_pos (by grind only) _))
        (rat_pow_pos (rat_pow_pos hmu0 24) _)
    have hden_nn : 0 ≤ denom_const := rat_le_of_lt hden_pos
    let target25 : Rat := ((D_wd * C_page0 ^ c_e.wd) ^ 25) / denom_const + 1
    have ht25_ge1 : 1 ≤ target25 := by
      have hnum_nn : 0 ≤ (D_wd * C_page0 ^ c_e.wd) ^ 25 :=
        rat_pow_nonneg (Rat.mul_nonneg hD_nn (rat_pow_nonneg hCp0_nn _)) 25
      have hdiv_nn := rat_div_nonneg hnum_nn hden_pos
      dsimp only [target25]
      exact Rat.le_trans (by grind only : (1 : Rat) ≤ 0 + 1)
        (by grind only : 0 + 1 ≤ ((D_wd * C_page0 ^ c_e.wd) ^ 25) / denom_const + 1)
    obtain ⟨C_req, hCreq1, hCreq_pow⟩ := rat_exists_pow_ge_const ht25_ge1 (d := 25 * wsum) (by omega)
    refine ⟨C_req, hCreq1, ?_⟩
    intro N i j G X_k Y L_k hi hj hlo hhi hdisj hY1 hY_third hmin_deg hLk_pos hLk_card hLk25 hcont hN_bound
    have hLk_nn : 0 ≤ L_k := rat_le_of_lt hLk_pos
    by_cases hBlueY : HasCliqueIn G.compl Y j
    · exact Or.inr (hasClique_of_hasCliqueIn hBlueY)
    · have hXk1 : 1 ≤ maskCard X_k := by
        exact Classical.byContradiction fun h0 => by
          have hz : ((maskCard X_k : Nat) : Rat) = 0 := by exact_mod_cast (by omega : maskCard X_k = 0)
          grind only
      have hdens_bip : p_e' ≤ bipRedDensity G X_k Y := by
        have h73 := hmin_deg X_k (fun _ h => h) hXk1
        rw [hp_eq] at hp_e'1
        grind only
      let C_page := C_page0 / ν_p ^ j
      have hνj_pos : 0 < ν_p ^ j := rat_pow_pos hν0 j
      have hCpage_pos : 0 < C_page := rat_div_pos (by grind only) hνj_pos
      have hW1 : ∀ (m : Nat) (Y' : Fin N → Bool), 1 ≤ m → m ≤ i → SubMask Y' Y →
          C_page ≤ ((maskCard Y' : Nat) : Rat) * c_e.lam ^ m → HasCliqueIn G Y' m := by
        intro m Y' hm1 _ hY'Y hcard
        dsimp only [C_page] at hcard
        have h1 : C_page0 ≤ ((maskCard Y' : Nat) : Rat) * c_e.lam ^ m * ν_p ^ j :=
          (rat_div_le_iff hνj_pos).mp hcard
        have hlam_m : c_e.lam ^ m ≤ ν_p ^ m := rat_pow_le_pow hlam_nn hlam_le m
        have hm2 := rat_mul_le_mul_right
          (rat_mul_le_mul_left hlam_m (nat_cast_nonneg (maskCard Y')))
          (rat_le_of_lt hνj_pos)
        cases hRam_p (maskCard Y') m j hm1 hj (Rat.le_trans h1 hm2) (G.induced Y') with
        | inl hR => exact hasCliqueIn_of_induced G Y' hR
        | inr hB => exfalso; exact hBlueY (hasCliqueIn_mono hY'Y (hasCliqueIn_compl_induced G Y' hB))
      let t_k := j - stepAt25 k j
      have htk_pos : 1 ≤ t_k := by have := stepAt25_lt_j hk_lt hj; omega
      have hcone := rat_pow_cone_le
        (rat_pow_pos hσ0 wsum) (rat_pow_pos hτ0 wsum)
        (rat_pow_pos hlam0 c_e.wd)
        (Rat.mul_pos (Rat.mul_pos (rat_pow_pos hrq0 c_e.wn) (rat_pow_pos hrm0 c_e.wn)) (rat_pow_pos hν0 c_e.wd))
        hΔ h_ea h_eb hlo hhi
      have hpN := Rat.le_trans hCreq_pow (rat_pow_le_pow (rat_nonneg_of_ge_one hCreq1) hN_bound (25 * wsum))
      have hexp_N : ((N : Rat) * σ ^ i * τ ^ j) ^ (25 * wsum) =
          (N : Rat) ^ (25 * wsum) * ((σ ^ wsum) ^ i * (τ ^ wsum) ^ j) ^ 25 := by
        rw [Nat.mul_comm 25 wsum, rat_pow_mul ((N : Rat) * σ ^ i * τ ^ j) wsum 25,
            rat_mul_pow ((N : Rat) * σ ^ i) (τ ^ j) wsum, rat_mul_pow (N : Rat) (σ ^ i) wsum,
            ← rat_pow_mul σ i wsum, Nat.mul_comm i wsum, rat_pow_mul σ wsum i,
            ← rat_pow_mul τ j wsum, Nat.mul_comm j wsum, rat_pow_mul τ wsum j,
            ← rat_mul_three_assoc ((N : Rat) ^ wsum) ((σ ^ wsum) ^ i) ((τ ^ wsum) ^ j),
            rat_mul_pow ((N : Rat) ^ wsum) ((σ ^ wsum) ^ i * (τ ^ wsum) ^ j) 25,
            ← rat_pow_mul (N : Rat) wsum 25, Nat.mul_comm wsum 25]
      rw [hexp_N] at hpN
      have hcone25 := rat_pow_le_pow
        (Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg hσ_nn wsum) i)
          (rat_pow_nonneg (rat_pow_nonneg hτ_nn wsum) j))
        hcone 25
      have hpN2 := Rat.le_trans hpN
        (rat_mul_le_mul_left hcone25 (rat_pow_nonneg (nat_cast_nonneg N) (25 * wsum)))
      have hbase_lhs : (D_wd * C_page0 ^ c_e.wd) ^ 25 ≤ target25 * denom_const :=
        rat_le_div_add_one_mul hden_pos
      have hmul_den := Rat.le_trans hbase_lhs (rat_mul_le_mul_right hpN2 hden_nn)
      have hrq_j : (r_qB ^ j) ^ 25 ≤ qB_prod ^ j := by
        rw [← rat_pow_mul r_qB j 25, Nat.mul_comm j 25, rat_pow_mul r_qB 25 j]
        exact rat_pow_le_pow (rat_pow_nonneg hrq_nn 25) hrq j
      have hXk25 : A_k * (N : Rat) ^ 25 * (r_qB ^ j) ^ 25 ≤ ((maskCard X_k : Nat) : Rat) ^ 25 := by
        have hm1 := rat_mul_le_mul_left hrq_j
          (Rat.mul_nonneg hAk_nn (rat_pow_nonneg (nat_cast_nonneg N) 25))
        exact Rat.le_trans hm1 (Rat.le_trans hLk25 (rat_pow_le_pow hLk_nn hLk_card 25))
      have hXk_wn : (A_k * (N : Rat) ^ 25 * (r_qB ^ j) ^ 25) ^ c_e.wn ≤
          (((maskCard X_k : Nat) : Rat) ^ c_e.wn) ^ 25 := by
        rw [← rat_pow_mul ((maskCard X_k : Nat) : Rat) c_e.wn 25, Nat.mul_comm c_e.wn 25,
            rat_pow_mul ((maskCard X_k : Nat) : Rat) 25 c_e.wn]
        exact rat_pow_le_pow
          (Rat.mul_nonneg (Rat.mul_nonneg hAk_nn (rat_pow_nonneg (nat_cast_nonneg N) 25))
            (rat_pow_nonneg (rat_pow_nonneg hrq_nn j) 25))
          hXk25 c_e.wn
      have hY_wd25 : ((1 : Rat) / 3) ^ (25 * c_e.wd) * (N : Rat) ^ (25 * c_e.wd) ≤
          (((maskCard Y : Nat) : Rat) ^ c_e.wd) ^ 25 := by
        rw [← rat_mul_pow ((1 : Rat) / 3) (N : Rat) (25 * c_e.wd),
            Nat.mul_comm 25 c_e.wd, rat_pow_mul (((1 : Rat) / 3) * (N : Rat)) c_e.wd 25]
        have hN3 : ((1 : Rat) / 3) * (N : Rat) = (N : Rat) / 3 := by grind only
        rw [hN3]
        exact rat_pow_le_pow (rat_pow_nonneg (rat_div_nonneg (nat_cast_nonneg N) (by grind only)) _)
          (rat_pow_le_pow (rat_div_nonneg (nat_cast_nonneg N) (by grind only)) hY_third c_e.wd) 25
      have hmu_tk : (c_e.mu ^ 24) ^ c_e.wn * ((r_mu_e ^ c_e.wn) ^ j) ^ 25 ≤
          (c_e.mu ^ (c_e.wn * t_k)) ^ 25 := by
        have htk25 : 25 * t_k ≤ (25 - k) * j + 24 := rem25_mul25_le (by omega)
        have hanti := rat_pow_anti_exp hmu_nn (rat_le_of_lt hmu1) htk25
        rw [rat_pow_add c_e.mu ((25 - k) * j) 24, rat_pow_mul c_e.mu (25 - k) j] at hanti
        have hrm_j : (r_mu_e ^ 25) ^ j ≤ (c_e.mu ^ (25 - k)) ^ j :=
          rat_pow_le_pow (rat_pow_nonneg hrm_nn 25) hrm j
        have hm1 := rat_mul_le_mul_right hrm_j (rat_pow_nonneg hmu_nn 24)
        have hm2 := Rat.le_trans hm1 hanti
        have hm_wn := rat_pow_le_pow
          (Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg hrm_nn 25) j)
            (rat_pow_nonneg hmu_nn 24))
          hm2 c_e.wn
        have hlhs_m : ((r_mu_e ^ 25) ^ j * c_e.mu ^ 24) ^ c_e.wn =
            (c_e.mu ^ 24) ^ c_e.wn * ((r_mu_e ^ c_e.wn) ^ j) ^ 25 := by
          rw [rat_mul_pow, ← rat_pow_mul r_mu_e 25 j, ← rat_pow_mul r_mu_e (25 * j) c_e.wn,
              ← rat_pow_mul r_mu_e c_e.wn j, ← rat_pow_mul r_mu_e (c_e.wn * j) 25]
          have hex : 25 * j * c_e.wn = c_e.wn * j * 25 := by ac_rfl
          rw [hex]
          exact rat_mul_comm_two _ _
        have hrhs_m : (c_e.mu ^ (25 * t_k)) ^ c_e.wn = (c_e.mu ^ (c_e.wn * t_k)) ^ 25 := by
          rw [← rat_pow_mul, ← rat_pow_mul]
          have hex : 25 * t_k * c_e.wn = c_e.wn * t_k * 25 := by ac_rfl
          rw [hex]
        rw [hlhs_m, hrhs_m] at hm_wn
        exact hm_wn
      have hprod_alg :
          ((N : Rat) ^ (25 * wsum) *
            (((c_e.lam ^ c_e.wd) ^ i * (r_qB ^ c_e.wn * r_mu_e ^ c_e.wn * ν_p ^ c_e.wd) ^ j) ^ 25)) *
          denom_const =
          ((A_k * (N : Rat) ^ 25 * (r_qB ^ j) ^ 25) ^ c_e.wn) *
          (((1 : Rat) / 3) ^ (25 * c_e.wd) * (N : Rat) ^ (25 * c_e.wd)) *
          ((c_e.mu ^ 24) ^ c_e.wn * ((r_mu_e ^ c_e.wn) ^ j) ^ 25) *
          ((c_e.lam ^ (c_e.wd * i)) ^ 25 * ((ν_p ^ c_e.wd) ^ j) ^ 25) := by
        dsimp only [denom_const, wsum]
        rw [Nat.mul_add 25 c_e.wn c_e.wd, rat_pow_add (N : Rat) (25 * c_e.wn) (25 * c_e.wd),
            rat_pow_mul (N : Rat) 25 c_e.wn,
            rat_mul_pow (A_k * (N : Rat) ^ 25) ((r_qB ^ j) ^ 25) c_e.wn,
            rat_mul_pow A_k ((N : Rat) ^ 25) c_e.wn,
            ← rat_pow_mul r_qB j 25, ← rat_pow_mul r_qB (j * 25) c_e.wn,
            rat_mul_pow ((c_e.lam ^ c_e.wd) ^ i) ((r_qB ^ c_e.wn * r_mu_e ^ c_e.wn * ν_p ^ c_e.wd) ^ j) 25,
            ← rat_pow_mul c_e.lam c_e.wd i,
            rat_mul_pow (r_qB ^ c_e.wn * r_mu_e ^ c_e.wn) (ν_p ^ c_e.wd) j,
            rat_mul_pow (r_qB ^ c_e.wn) (r_mu_e ^ c_e.wn) j,
            rat_mul_pow ((r_qB ^ c_e.wn) ^ j * (r_mu_e ^ c_e.wn) ^ j) ((ν_p ^ c_e.wd) ^ j) 25,
            rat_mul_pow ((r_qB ^ c_e.wn) ^ j) ((r_mu_e ^ c_e.wn) ^ j) 25,
            ← rat_pow_mul r_qB c_e.wn j, ← rat_pow_mul r_qB (c_e.wn * j) 25]
        have hex : j * 25 * c_e.wn = c_e.wn * j * 25 := by ac_rfl
        rw [hex]
        exact rat_alg_finish _ _ _ _ _ _ _ _ _
      rw [hprod_alg] at hmul_den
      have hm12 := rat_mul_le_mul hXk_wn hY_wd25
        (rat_pow_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hAk_nn
          (rat_pow_nonneg (nat_cast_nonneg N) 25))
          (rat_pow_nonneg (rat_pow_nonneg hrq_nn j) 25)) c_e.wn)
        (rat_pow_nonneg (rat_pow_nonneg (nat_cast_nonneg (maskCard Y)) c_e.wd) 25)
      have hm123 := rat_mul_le_mul hm12 hmu_tk
        (Rat.mul_nonneg
          (rat_pow_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hAk_nn
            (rat_pow_nonneg (nat_cast_nonneg N) 25))
            (rat_pow_nonneg (rat_pow_nonneg hrq_nn j) 25)) c_e.wn)
          (Rat.mul_nonneg (rat_pow_nonneg (by grind only) _)
            (rat_pow_nonneg (nat_cast_nonneg N) _)))
        (rat_pow_nonneg (rat_pow_nonneg hmu_nn _) 25)
      have htail_nn : 0 ≤ (c_e.lam ^ (c_e.wd * i)) ^ 25 * ((ν_p ^ c_e.wd) ^ j) ^ 25 :=
        Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg hlam_nn _) 25)
          (rat_pow_nonneg (rat_pow_nonneg (rat_pow_nonneg hν_nn _) j) 25)
      have hall25 := Rat.le_trans hmul_den (rat_mul_le_mul_right hm123 htail_nn)
      have hrhs25_eq :
          ((((maskCard X_k : Nat) : Rat) ^ c_e.wn) ^ 25 *
            (((maskCard Y : Nat) : Rat) ^ c_e.wd) ^ 25 *
            (c_e.mu ^ (c_e.wn * t_k)) ^ 25) *
          ((c_e.lam ^ (c_e.wd * i)) ^ 25 * ((ν_p ^ c_e.wd) ^ j) ^ 25) =
          ((((maskCard X_k : Nat) : Rat) ^ c_e.wn * ((maskCard Y : Nat) : Rat) ^ c_e.wd *
            c_e.lam ^ (c_e.wd * i) * c_e.mu ^ (c_e.wn * t_k)) * (ν_p ^ c_e.wd) ^ j) ^ 25 := by
        rw [rat_mul_pow, rat_mul_pow, rat_mul_pow, rat_mul_pow]
        exact rat_alg_five_group _ _ _ _ _
      rw [hrhs25_eq] at hall25
      have hbase1 := rat_le_of_pow25_le
        (Rat.mul_nonneg hD_nn (rat_pow_nonneg hCp0_nn c_e.wd))
        (Rat.mul_nonneg
          (Rat.mul_nonneg
            (Rat.mul_nonneg
              (Rat.mul_nonneg (rat_pow_nonneg (nat_cast_nonneg (maskCard X_k)) _)
                (rat_pow_nonneg (nat_cast_nonneg (maskCard Y)) _))
              (rat_pow_nonneg hlam_nn _))
            (rat_pow_nonneg hmu_nn _))
          (rat_pow_nonneg (rat_pow_nonneg hν_nn c_e.wd) j))
        hall25
      have hsize_W2 : D_wd * C_page ^ c_e.wd ≤
          ((maskCard X_k : Nat) : Rat) ^ c_e.wn * ((maskCard Y : Nat) : Rat) ^ c_e.wd *
            c_e.lam ^ (c_e.wd * i) * c_e.mu ^ (c_e.wn * t_k) := by
        dsimp only [C_page]
        have hνj_ne : ν_p ^ j ≠ 0 := rat_ne_zero_of_pos hνj_pos
        rw [rat_div_pow C_page0 (ν_p ^ j) hνj_ne c_e.wd,
            ← rat_pow_mul ν_p j c_e.wd, Nat.mul_comm j c_e.wd, rat_pow_mul ν_p c_e.wd j]
        have hνwdj_pos : 0 < (ν_p ^ c_e.wd) ^ j := rat_pow_pos (rat_pow_pos hν0 c_e.wd) j
        apply rat_le_of_mul_le_mul_right hνwdj_pos
        have hνwdj_ne : (ν_p ^ c_e.wd) ^ j ≠ 0 := rat_ne_zero_of_pos hνwdj_pos
        have hlhs_c : (D_wd * (C_page0 ^ c_e.wd / (ν_p ^ c_e.wd) ^ j)) * (ν_p ^ c_e.wd) ^ j =
            D_wd * C_page0 ^ c_e.wd := by
          have hc := rat_div_mul_cancel (a := C_page0 ^ c_e.wd) hνwdj_ne
          grind only
        rw [hlhs_c]; exact hbase1
      cases hThm32 G X_k Y i t_k C_page hdisj hXk1 hY1 hi htk_pos hCpage_pos hW1 hdens_bip hsize_W2 with
      | inl hRed => exact Or.inl (hasClique_of_hasCliqueIn hRed)
      | inr hBlue => exact Or.inr (hcont hBlue)
  | @step k qB_prod c_d qB r_qB0 r_qB1 r_j0 r_j1 hk_lt hlam_le hqB_pos hqB_lt
      hr0_pos hr1_pos hj0_pos hj1_pos hr0 hr1 hj0 hj1 h_0a h_0b h_1a h_1b rest ih =>
    intro A_k hAk_pos hAk_le1
    have hadm_d : AdmissiblePair c_d.lam ν_p :=
      admissible_mono_left c_d.h_param.2.2.2.2.1 hlam_le hadm_sym
    obtain ⟨C_stage, hCst1, hStage⟩ := blue_descent_one_stage c_d hadm_d hqB_pos hqB_lt
    have hp_cd_pos : 0 < c_d.p := by
      have h1 := c_d.p_star_pos
      unfold KappaCert.p_star at h1
      have h2 : (0 : Rat) < ((c_d.km * c_d.wn : Nat) : Rat) := by
        have := c_d.h_nat.1; have := c_d.h_nat.2.2.1
        exact_mod_cast Nat.mul_pos (by omega : 0 < c_d.km) (by omega : 0 < c_d.wn)
      have := rat_div_pos (by grind only : (0 : Rat) < 1) h2
      grind only
    have hqB_lt1 : qB < 1 := by grind only
    have hqB_nn : 0 ≤ qB := rat_le_of_lt hqB_pos
    have hAk_nn : 0 ≤ A_k := rat_le_of_lt hAk_pos
    let A_next : Rat := A_k * qB ^ 24
    have hAnext_pos : 0 < A_next := Rat.mul_pos hAk_pos (rat_pow_pos hqB_pos 24)
    have hAnext_nn : 0 ≤ A_next := rat_le_of_lt hAnext_pos
    have hAnext_le1 : A_next ≤ 1 := by
      dsimp only [A_next]
      have hp : qB ^ 24 ≤ 1 := rat_pow_le_one hqB_nn (rat_le_of_lt hqB_lt1) 24
      have hm := rat_mul_le_mul hAk_le1 hp hAk_nn (by grind only)
      grind only
    obtain ⟨C_rest, hCrest1, hRest⟩ := ih (Rat.mul_pos hqB_prod_pos hqB_pos) hAnext_pos hAnext_le1
    obtain ⟨hν0, hν1, _, _, _, _, _⟩ := hadm_sym
    have hν_nn : 0 ≤ ν_p := rat_le_of_lt hν0
    have hlam0 : 0 < c_d.lam := c_d.h_param.2.2.2.2.1
    have hmu0 : 0 < c_d.mu := c_d.h_param.2.2.1
    have hmu1 : c_d.mu < 1 := c_d.h_param.2.2.2.1
    have hlam_nn : 0 ≤ c_d.lam := rat_le_of_lt hlam0
    have hmu_nn : 0 ≤ c_d.mu := rat_le_of_lt hmu0
    have hr0_nn : 0 ≤ r_qB0 := rat_le_of_lt hr0_pos
    have hr1_nn : 0 ≤ r_qB1 := rat_le_of_lt hr1_pos
    have hj0_nn : 0 ≤ r_j0 := rat_le_of_lt hj0_pos
    have hj1_nn : 0 ≤ r_j1 := rat_le_of_lt hj1_pos
    have hqBp_nn : 0 ≤ qB_prod := rat_le_of_lt hqB_prod_pos
    let wsum := c_d.wn + c_d.wd
    let B_j : Rat := ν_p ^ c_d.wd * c_d.mu ^ c_d.wn
    have hBj_pos : 0 < B_j := Rat.mul_pos (rat_pow_pos hν0 c_d.wd) (rat_pow_pos hmu0 c_d.wn)
    have hBj_nn : 0 ≤ B_j := rat_le_of_lt hBj_pos
    have hBj_le1 : B_j ≤ 1 := by
      have h1 : ν_p ^ c_d.wd ≤ 1 := rat_pow_le_one hν_nn (rat_le_of_lt hν1) _
      have h2 : c_d.mu ^ c_d.wn ≤ 1 := rat_pow_le_one hmu_nn (rat_le_of_lt hmu1) _
      have hm := rat_mul_le_mul h1 h2 (rat_pow_nonneg hν_nn _) (by grind only)
      dsimp only [B_j]; grind only
    let denom_d : Rat := A_next ^ wsum * B_j ^ 24
    have hdend_pos : 0 < denom_d := Rat.mul_pos (rat_pow_pos hAnext_pos wsum) (rat_pow_pos hBj_pos 24)
    have hdend_nn : 0 ≤ denom_d := rat_le_of_lt hdend_pos
    let target25_d : Rat := (C_stage ^ 25) / denom_d + 1
    have ht25d_ge1 : 1 ≤ target25_d := by
      have hdiv_nn := rat_div_nonneg (rat_pow_nonneg (rat_nonneg_of_ge_one hCst1) 25) hdend_pos
      dsimp only [target25_d]
      grind only
    obtain ⟨C_here, hChere1, hChere_pow⟩ :=
      rat_exists_pow_ge_const ht25d_ge1 (d := 25 * wsum) (by have := c_d.h_nat.1; omega)
    refine ⟨C_here + C_rest, by grind only, ?_⟩
    intro N i j G X_k Y L_k hi hj hlo hhi hdisj hY1 hY_third hmin_deg hLk_pos hLk_card hLk25 hcont hN_bound
    have hLk_nn : 0 ≤ L_k := rat_le_of_lt hLk_pos
    have hN_here : C_here ≤ (N : Rat) * σ ^ i * τ ^ j := by grind only
    have hN_rest : C_rest ≤ (N : Rat) * σ ^ i * τ ^ j := by grind only
    let Δ_k := stageSteps25 k j
    let t_k := j - stepAt25 k j
    have hΔ_lt : Δ_k < t_k := stageSteps25_lt_rem hk_lt hj
    have hpN := Rat.le_trans hChere_pow (rat_pow_le_pow (rat_nonneg_of_ge_one hChere1) hN_here (25 * wsum))
    have hexp_N : ((N : Rat) * σ ^ i * τ ^ j) ^ (25 * wsum) =
        (N : Rat) ^ (25 * wsum) * ((σ ^ wsum) ^ i * (τ ^ wsum) ^ j) ^ 25 := by
      rw [Nat.mul_comm 25 wsum, rat_pow_mul ((N : Rat) * σ ^ i * τ ^ j) wsum 25,
          rat_mul_pow ((N : Rat) * σ ^ i) (τ ^ j) wsum, rat_mul_pow (N : Rat) (σ ^ i) wsum,
          ← rat_pow_mul σ i wsum, Nat.mul_comm i wsum, rat_pow_mul σ wsum i,
          ← rat_pow_mul τ j wsum, Nat.mul_comm j wsum, rat_pow_mul τ wsum j,
          ← rat_mul_three_assoc ((N : Rat) ^ wsum) ((σ ^ wsum) ^ i) ((τ ^ wsum) ^ j),
          rat_mul_pow ((N : Rat) ^ wsum) ((σ ^ wsum) ^ i * (τ ^ wsum) ^ j) 25,
          ← rat_pow_mul (N : Rat) wsum 25, Nat.mul_comm wsum 25]
    rw [hexp_N] at hpN
    have hbase_d : C_stage ^ 25 ≤ target25_d * denom_d :=
      rat_le_div_add_one_mul hdend_pos
    have h_start_d : C_stage ≤ L_k ^ wsum * c_d.lam ^ (c_d.wd * i) * B_j ^ t_k := by
      have hcone0 := rat_pow_cone_le
        (rat_pow_pos hσ0 wsum) (rat_pow_pos hτ0 wsum)
        (rat_pow_pos hlam0 c_d.wd)
        (Rat.mul_pos (rat_pow_pos hr0_pos wsum) hj0_pos)
        hΔ h_0a h_0b hlo hhi
      have hcone0_25 := rat_pow_le_pow
        (Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg hσ_nn wsum) i)
          (rat_pow_nonneg (rat_pow_nonneg hτ_nn wsum) j)) hcone0 25
      have hp0 := Rat.le_trans hbase_d (rat_mul_le_mul_right
        (Rat.le_trans hpN (rat_mul_le_mul_left hcone0_25 (rat_pow_nonneg (nat_cast_nonneg N) _)))
        hdend_nn)
      have hr0_j : (r_qB0 ^ j) ^ 25 ≤ qB_prod ^ j := by
        rw [← rat_pow_mul r_qB0 j 25, Nat.mul_comm j 25, rat_pow_mul r_qB0 25 j]
        exact rat_pow_le_pow (rat_pow_nonneg hr0_nn 25) hr0 j
      have hL0_25 : (A_next * (N : Rat) ^ 25 * (r_qB0 ^ j) ^ 25) ^ wsum ≤ (L_k ^ wsum) ^ 25 := by
        have h1 : A_next * (N : Rat) ^ 25 * (r_qB0 ^ j) ^ 25 ≤ A_k * (N : Rat) ^ 25 * qB_prod ^ j := by
          have hpq : qB ^ 24 ≤ 1 := rat_pow_le_one hqB_nn (rat_le_of_lt hqB_lt1) 24
          have hA_le : A_next ≤ A_k := by
            dsimp only [A_next]; have hm := rat_mul_le_mul_left hpq hAk_nn; grind only
          have hm1 := rat_mul_le_mul_right hA_le (rat_pow_nonneg (nat_cast_nonneg N) 25)
          exact rat_mul_le_mul hm1 hr0_j
            (Rat.mul_nonneg hAnext_nn (rat_pow_nonneg (nat_cast_nonneg N) 25))
            (rat_pow_nonneg hqBp_nn j)
        have h2 := Rat.le_trans h1 hLk25
        rw [← rat_pow_mul L_k wsum 25, Nat.mul_comm wsum 25, rat_pow_mul L_k 25 wsum]
        exact rat_pow_le_pow
          (Rat.mul_nonneg (Rat.mul_nonneg hAnext_nn (rat_pow_nonneg (nat_cast_nonneg N) 25))
            (rat_pow_nonneg (rat_pow_nonneg hr0_nn j) 25)) h2 wsum
      have hBj0_25 : B_j ^ 24 * (r_j0 ^ j) ^ 25 ≤ (B_j ^ t_k) ^ 25 := by
        have htk25 : 25 * t_k ≤ (25 - k) * j + 24 := rem25_mul25_le (by omega)
        have hanti := rat_pow_anti_exp hBj_nn hBj_le1 htk25
        rw [rat_pow_add B_j ((25 - k) * j) 24, rat_pow_mul B_j (25 - k) j,
            Nat.mul_comm 25 t_k, rat_pow_mul B_j t_k 25] at hanti
        have hj0_j : (r_j0 ^ j) ^ 25 ≤ (B_j ^ (25 - k)) ^ j := by
          rw [← rat_pow_mul r_j0 j 25, Nat.mul_comm j 25, rat_pow_mul r_j0 25 j]
          exact rat_pow_le_pow (rat_pow_nonneg hj0_nn 25) hj0 j
        have hm := rat_mul_le_mul_left hj0_j (rat_pow_nonneg hBj_nn 24)
        rw [rat_mul_comm_two (B_j ^ 24) ((B_j ^ (25 - k)) ^ j)] at hm
        exact Rat.le_trans hm hanti
      have halg0 : ((N : Rat) ^ (25 * wsum) *
          (((c_d.lam ^ c_d.wd) ^ i * (r_qB0 ^ wsum * r_j0) ^ j) ^ 25)) * denom_d =
          ((A_next * (N : Rat) ^ 25 * (r_qB0 ^ j) ^ 25) ^ wsum) *
          (B_j ^ 24 * (r_j0 ^ j) ^ 25) * ((c_d.lam ^ (c_d.wd * i)) ^ 25) := by
        dsimp only [denom_d]
        rw [rat_pow_mul (N : Rat) 25 wsum,
            rat_mul_pow (A_next * (N : Rat) ^ 25) ((r_qB0 ^ j) ^ 25) wsum,
            rat_mul_pow A_next ((N : Rat) ^ 25) wsum,
            ← rat_pow_mul r_qB0 j 25, ← rat_pow_mul r_qB0 (j * 25) wsum,
            rat_mul_pow ((c_d.lam ^ c_d.wd) ^ i) ((r_qB0 ^ wsum * r_j0) ^ j) 25,
            ← rat_pow_mul c_d.lam c_d.wd i,
            rat_mul_pow (r_qB0 ^ wsum) r_j0 j,
            rat_mul_pow ((r_qB0 ^ wsum) ^ j) (r_j0 ^ j) 25,
            ← rat_pow_mul r_qB0 wsum j, ← rat_pow_mul r_qB0 (wsum * j) 25]
        have hex : j * 25 * wsum = wsum * j * 25 := by ac_rfl
        rw [hex]
        exact rat_alg_step _ _ _ _ _ _
      rw [halg0] at hp0
      have hm12 := rat_mul_le_mul hL0_25 hBj0_25
        (rat_pow_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hAnext_nn
          (rat_pow_nonneg (nat_cast_nonneg N) 25))
          (rat_pow_nonneg (rat_pow_nonneg hr0_nn j) 25)) wsum)
        (rat_pow_nonneg (rat_pow_nonneg hBj_nn t_k) 25)
      have hm123 := Rat.le_trans hp0 (rat_mul_le_mul_right hm12
        (rat_pow_nonneg (rat_pow_nonneg hlam_nn _) 25))
      have hrhs_eq : ((L_k ^ wsum) ^ 25 * (B_j ^ t_k) ^ 25) * (c_d.lam ^ (c_d.wd * i)) ^ 25 =
          (L_k ^ wsum * c_d.lam ^ (c_d.wd * i) * B_j ^ t_k) ^ 25 :=
        rat_pow25_swap23 (L_k ^ wsum) (B_j ^ t_k) (c_d.lam ^ (c_d.wd * i))
      rw [hrhs_eq] at hm123
      exact rat_le_of_pow25_le (rat_nonneg_of_ge_one hCst1)
        (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg hLk_nn wsum)
          (rat_pow_nonneg hlam_nn _)) (rat_pow_nonneg hBj_nn t_k)) hm123
    have hLnext25 : A_next * (N : Rat) ^ 25 * (qB_prod * qB) ^ j ≤ (L_k * qB ^ Δ_k) ^ 25 := by
      have hΔ25 : 25 * Δ_k ≤ j + 24 := stageSteps25_mul25_le
      have hqB_anti : qB ^ (j + 24) ≤ (qB ^ Δ_k) ^ 25 := by
        rw [← rat_pow_mul qB Δ_k 25, Nat.mul_comm Δ_k 25]
        exact rat_pow_anti_exp hqB_nn (rat_le_of_lt hqB_lt1) hΔ25
      rw [rat_pow_add qB j 24] at hqB_anti
      have hm := rat_mul_le_mul hLk25 hqB_anti
        (Rat.mul_nonneg (Rat.mul_nonneg hAk_nn (rat_pow_nonneg (nat_cast_nonneg N) 25))
          (rat_pow_nonneg hqBp_nn j))
        (rat_pow_nonneg (rat_pow_nonneg hqB_nn Δ_k) 25)
      rw [← rat_mul_pow L_k (qB ^ Δ_k) 25] at hm
      have hlhs_eq : (A_k * (N : Rat) ^ 25 * qB_prod ^ j) * (qB ^ j * qB ^ 24) =
          A_next * (N : Rat) ^ 25 * (qB_prod * qB) ^ j := by
        dsimp only [A_next]; rw [rat_mul_pow qB_prod qB j]
        exact rat_alg_lnext _ _ _ _ _
      rw [hlhs_eq] at hm; exact hm
    have htk_sub_eq : t_k - Δ_k = j - stepAt25 (k + 1) j := by
      dsimp only [t_k, Δ_k, stageSteps25]
      have h1 := stepAt25_mono (k := k) (j := j)
      have h2 := stepAt25_lt_j hk_lt hj
      omega
    have h_end_d : C_stage ≤ (L_k * qB ^ Δ_k) ^ wsum * c_d.lam ^ (c_d.wd * i) * B_j ^ (t_k - Δ_k) := by
      have hcone1 := rat_pow_cone_le
        (rat_pow_pos hσ0 wsum) (rat_pow_pos hτ0 wsum)
        (rat_pow_pos hlam0 c_d.wd)
        (Rat.mul_pos (rat_pow_pos hr1_pos wsum) hj1_pos)
        hΔ h_1a h_1b hlo hhi
      have hcone1_25 := rat_pow_le_pow
        (Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg hσ_nn wsum) i)
          (rat_pow_nonneg (rat_pow_nonneg hτ_nn wsum) j)) hcone1 25
      have hp1 := Rat.le_trans hbase_d (rat_mul_le_mul_right
        (Rat.le_trans hpN (rat_mul_le_mul_left hcone1_25 (rat_pow_nonneg (nat_cast_nonneg N) _)))
        hdend_nn)
      have hr1_j : (r_qB1 ^ j) ^ 25 ≤ (qB_prod * qB) ^ j := by
        rw [← rat_pow_mul r_qB1 j 25, Nat.mul_comm j 25, rat_pow_mul r_qB1 25 j]
        exact rat_pow_le_pow (rat_pow_nonneg hr1_nn 25) hr1 j
      have hL1_25 : (A_next * (N : Rat) ^ 25 * (r_qB1 ^ j) ^ 25) ^ wsum ≤ ((L_k * qB ^ Δ_k) ^ wsum) ^ 25 := by
        have h1 := rat_mul_le_mul_left hr1_j
          (Rat.mul_nonneg hAnext_nn (rat_pow_nonneg (nat_cast_nonneg N) 25))
        have h2 := Rat.le_trans h1 hLnext25
        rw [← rat_pow_mul (L_k * qB ^ Δ_k) wsum 25, Nat.mul_comm wsum 25,
            rat_pow_mul (L_k * qB ^ Δ_k) 25 wsum]
        exact rat_pow_le_pow
          (Rat.mul_nonneg (Rat.mul_nonneg hAnext_nn (rat_pow_nonneg (nat_cast_nonneg N) 25))
            (rat_pow_nonneg (rat_pow_nonneg hr1_nn j) 25)) h2 wsum
      have hBj1_25 : B_j ^ 24 * (r_j1 ^ j) ^ 25 ≤ (B_j ^ (t_k - Δ_k)) ^ 25 := by
        rw [htk_sub_eq]
        have htk25 : 25 * (j - stepAt25 (k + 1) j) ≤ (25 - (k + 1)) * j + 24 := rem25_mul25_le (by omega)
        have hanti := rat_pow_anti_exp hBj_nn hBj_le1 htk25
        rw [rat_pow_add B_j ((25 - (k + 1)) * j) 24, rat_pow_mul B_j (25 - (k + 1)) j,
            Nat.mul_comm 25 (j - stepAt25 (k + 1) j), rat_pow_mul B_j (j - stepAt25 (k + 1) j) 25] at hanti
        have hj1_j : (r_j1 ^ j) ^ 25 ≤ (B_j ^ (25 - (k + 1))) ^ j := by
          rw [← rat_pow_mul r_j1 j 25, Nat.mul_comm j 25, rat_pow_mul r_j1 25 j]
          exact rat_pow_le_pow (rat_pow_nonneg hj1_nn 25) hj1 j
        have hm := rat_mul_le_mul_left hj1_j (rat_pow_nonneg hBj_nn 24)
        rw [rat_mul_comm_two (B_j ^ 24) ((B_j ^ (25 - (k + 1))) ^ j)] at hm
        exact Rat.le_trans hm hanti
      have halg1 : ((N : Rat) ^ (25 * wsum) *
          (((c_d.lam ^ c_d.wd) ^ i * (r_qB1 ^ wsum * r_j1) ^ j) ^ 25)) * denom_d =
          ((A_next * (N : Rat) ^ 25 * (r_qB1 ^ j) ^ 25) ^ wsum) *
          (B_j ^ 24 * (r_j1 ^ j) ^ 25) * ((c_d.lam ^ (c_d.wd * i)) ^ 25) := by
        dsimp only [denom_d]
        rw [rat_pow_mul (N : Rat) 25 wsum,
            rat_mul_pow (A_next * (N : Rat) ^ 25) ((r_qB1 ^ j) ^ 25) wsum,
            rat_mul_pow A_next ((N : Rat) ^ 25) wsum,
            ← rat_pow_mul r_qB1 j 25, ← rat_pow_mul r_qB1 (j * 25) wsum,
            rat_mul_pow ((c_d.lam ^ c_d.wd) ^ i) ((r_qB1 ^ wsum * r_j1) ^ j) 25,
            ← rat_pow_mul c_d.lam c_d.wd i,
            rat_mul_pow (r_qB1 ^ wsum) r_j1 j,
            rat_mul_pow ((r_qB1 ^ wsum) ^ j) (r_j1 ^ j) 25,
            ← rat_pow_mul r_qB1 wsum j, ← rat_pow_mul r_qB1 (wsum * j) 25]
        have hex : j * 25 * wsum = wsum * j * 25 := by ac_rfl
        rw [hex]
        exact rat_alg_step _ _ _ _ _ _
      rw [halg1] at hp1
      have hm12 := rat_mul_le_mul hL1_25 hBj1_25
        (rat_pow_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hAnext_nn
          (rat_pow_nonneg (nat_cast_nonneg N) 25))
          (rat_pow_nonneg (rat_pow_nonneg hr1_nn j) 25)) wsum)
        (rat_pow_nonneg (rat_pow_nonneg hBj_nn (t_k - Δ_k)) 25)
      have hm123 := Rat.le_trans hp1 (rat_mul_le_mul_right hm12
        (rat_pow_nonneg (rat_pow_nonneg hlam_nn _) 25))
      have hrhs_eq : (((L_k * qB ^ Δ_k) ^ wsum) ^ 25 * (B_j ^ (t_k - Δ_k)) ^ 25) *
          (c_d.lam ^ (c_d.wd * i)) ^ 25 =
          ((L_k * qB ^ Δ_k) ^ wsum * c_d.lam ^ (c_d.wd * i) * B_j ^ (t_k - Δ_k)) ^ 25 :=
        rat_pow25_swap23 ((L_k * qB ^ Δ_k) ^ wsum) (B_j ^ (t_k - Δ_k)) (c_d.lam ^ (c_d.wd * i))
      rw [hrhs_eq] at hm123
      exact rat_le_of_pow25_le (rat_nonneg_of_ge_one hCst1)
        (Rat.mul_nonneg (Rat.mul_nonneg
          (rat_pow_nonneg (Rat.mul_nonneg hLk_nn (rat_pow_nonneg hqB_nn Δ_k)) wsum)
          (rat_pow_nonneg hlam_nn _))
          (rat_pow_nonneg hBj_nn (t_k - Δ_k))) hm123
    cases hStage G Δ_k hi hΔ_lt hLk_pos hLk_card h_start_d h_end_d with
    | inl hRed => exact Or.inl (hasClique_of_hasCliqueIn hRed)
    | inr hrest =>
      cases hrest with
      | inl hBlue => exact Or.inr (hcont hBlue)
      | inr hex =>
        obtain ⟨X_next, hsub_next, hL_next_card, hcont_stage⟩ := hex
        have hdisj_next : DisjointMask X_next Y := fun x hx => hdisj x (hsub_next x hx)
        have hmin_next : ∀ X' : Fin N → Bool, SubMask X' X_next → 1 ≤ maskCard X' →
            ((73 : Rat) / 100) ≤ bipRedDensity G X' Y :=
          fun X' hsub' => hmin_deg X' (fun x hx => hsub_next x (hsub' x hx))
        have hcont_next : HasCliqueIn G.compl X_next (j - stepAt25 (k + 1) j) → HasClique G.compl j := by
          intro hcl
          rw [← htk_sub_eq] at hcl
          exact hcont (hcont_stage hcl)
        exact hRest G X_next Y hi hj hlo hhi hdisj_next hY1 hY_third hmin_next
          (Rat.mul_pos hLk_pos (rat_pow_pos hqB_pos Δ_k)) hL_next_card hLnext25 hcont_next hN_rest


/-! ## Section 5: Sharpened Multicolor Ramsey Bounds (`R_3(k) ≤ 24.13^k` and `R_4(k) ≤ 248.50^k`) -/

/-- **Sharpened Multicolor Bound (`improved_three_colors_24_13`):**
    For every sufficiently large integer $k$, $R_3(k) \le (2413 / 100)^k$. -/
theorem improved_three_colors_24_13 :
    ∃ K₀ : Nat, 1 ≤ K₀ ∧
      ∀ (k N : Nat), K₀ ≤ k →
        100 ^ k * N ≥ 2413 ^ k →
        ∀ col : EdgeColoring 3 N, ∃ i : Fin 3, HasMonoClique col i k := by
  have hlvl0 : LevelAdmissible 3 0 1 1 := zero_admissible_one_one (by decide)
  have hlvl1 : LevelAdmissible 3 1 ((405913 : Rat) / (1000000 : Rat)) ((1576401 : Rat) / (1000000 : Rat)) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl0 opt_r3_s1_cert
      (h := ((1 : Rat) / (1 : Rat))) (T := ((405913 : Rat) / (1000000 : Rat))) (B' := ((1576401 : Rat) / (1000000 : Rat)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [opt_r3_s1_cert]; grind only
    · dsimp only [opt_r3_s1_cert]; grind only
    · grind only
    · dsimp only [opt_r3_s1_cert]
      have hc : (((1 - 1 : Nat) : Rat)) = (0 : Rat) := by exact_mod_cast rfl
      rw [hc]; grind only
    · grind only
    · dsimp only [opt_r3_s1_cert]; grind only
    · dsimp only [opt_r3_s1_cert]
      have hc : (((1 - 1 : Nat) : Rat)) = (0 : Rat) := by exact_mod_cast rfl
      rw [hc]
      have heq1 : (1 : Rat) - ((101657 : Rat) / (500000 : Rat)) = ((398343 : Rat) / (500000 : Rat)) := by grind only
      have heq2 : ((6199 : Rat) / (20000 : Rat)) - (0 : Rat) * ((1 : Rat) / (1 : Rat)) = ((6199 : Rat) / (20000 : Rat)) := by grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 405913 1000000 7 398343 500000 2 6199 20000 5 (by decide) (by decide) (by decide) (by decide)
    · grind only
    · dsimp only [opt_r3_s1_cert]
      have heqB : (1 : Rat) = (1 : Rat) / (1 : Rat) := by grind only
      conv => lhs; rw [heqB]
      exact rat_pow_le_Bprime_of_nat 1 1 2 1576401 1000000 7 101657 500000 1 1 5 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlvl2 : LevelAdmissible 3 2 ((44661 : Rat) / (250000 : Rat)) ((266543 : Rat) / (50000 : Rat)) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl1 opt_r3_s2_cert
      (h := ((46269 : Rat) / (125000 : Rat))) (T := ((44661 : Rat) / (250000 : Rat))) (B' := ((266543 : Rat) / (50000 : Rat)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [opt_r3_s2_cert]; grind only
    · dsimp only [opt_r3_s2_cert]; grind only
    · grind only
    · dsimp only [opt_r3_s2_cert]
      have hc : (((2 - 1 : Nat) : Rat)) = (1 : Rat) := by exact_mod_cast rfl
      rw [hc]; grind only
    · grind only
    · dsimp only [opt_r3_s2_cert]; grind only
    · dsimp only [opt_r3_s2_cert]
      have hc : (((2 - 1 : Nat) : Rat)) = (1 : Rat) := by exact_mod_cast rfl
      rw [hc]
      have heq1 : ((405913 : Rat) / (1000000 : Rat)) - ((100269 : Rat) / (500000 : Rat)) = ((1643 : Rat) / (8000 : Rat)) := by grind only
      have heq2 : ((102023 : Rat) / (200000 : Rat)) - (1 : Rat) * ((46269 : Rat) / (125000 : Rat)) = ((139963 : Rat) / (1000000 : Rat)) := by grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 44661 250000 11 1643 8000 7 139963 1000000 4 (by decide) (by decide) (by decide) (by decide)
    · grind only
    · dsimp only [opt_r3_s2_cert]
      exact rat_pow_le_Bprime_of_nat 1576401 1000000 7 266543 50000 11 100269 500000 46269 125000 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlvl3 : LevelAdmissible 3 3 0 ((24129 : Rat) / (1000 : Rat)) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl2 opt_r3_s3_cert
      (h := ((72521 : Rat) / (250000 : Rat))) (T := 0) (B' := ((24129 : Rat) / (1000 : Rat)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [opt_r3_s3_cert]; grind only
    · dsimp only [opt_r3_s3_cert]; grind only
    · grind only
    · dsimp only [opt_r3_s3_cert]
      have hc : (((3 - 1 : Nat) : Rat)) = (2 : Rat) := by exact_mod_cast rfl
      rw [hc]; grind only
    · grind only
    · dsimp only [opt_r3_s3_cert]; grind only
    · rw [rat_zero_pow (by decide : 1 ≤ opt_r3_s3_cert.wn + opt_r3_s3_cert.wd)]
      dsimp only [opt_r3_s3_cert]
      have hc : (((3 - 1 : Nat) : Rat)) = (2 : Rat) := by exact_mod_cast rfl
      rw [hc]
      exact Rat.mul_nonneg (rat_pow_nonneg (by grind only) _) (rat_pow_nonneg (by grind only) _)
    · grind only
    · dsimp only [opt_r3_s3_cert]
      exact rat_pow_le_Bprime_of_nat 266543 50000 10 24129 1000 13 178643 1000000 72521 250000 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact diagonal_multicolor_of_level_r (num := 2413) (den := 100) (by decide) hlvl3 (by grind only)

/-- **Sharpened Multicolor Bound (`improved_four_colors_248_50`):**
    For every sufficiently large integer $k$, $R_4(k) \le (497 / 2)^k$. -/
theorem improved_four_colors_248_50 :
    ∃ K₀ : Nat, 1 ≤ K₀ ∧
      ∀ (k N : Nat), K₀ ≤ k →
        2 ^ k * N ≥ 497 ^ k →
        ∀ col : EdgeColoring 4 N, ∃ i : Fin 4, HasMonoClique col i k := by
  have hlvl0 : LevelAdmissible 4 0 1 1 := zero_admissible_one_one (by decide)
  have hlvl1 : LevelAdmissible 4 1 ((527963 : Rat) / (1000000 : Rat)) ((1001973 : Rat) / (500000 : Rat)) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl0 opt_r4_s1_cert
      (h := ((1 : Rat) / (1 : Rat))) (T := ((527963 : Rat) / (1000000 : Rat))) (B' := ((1001973 : Rat) / (500000 : Rat)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [opt_r4_s1_cert]; grind only
    · dsimp only [opt_r4_s1_cert]; grind only
    · grind only
    · dsimp only [opt_r4_s1_cert]
      have hc : (((1 - 1 : Nat) : Rat)) = (0 : Rat) := by exact_mod_cast rfl
      rw [hc]; grind only
    · grind only
    · dsimp only [opt_r4_s1_cert]; grind only
    · dsimp only [opt_r4_s1_cert]
      have hc : (((1 - 1 : Nat) : Rat)) = (0 : Rat) := by exact_mod_cast rfl
      rw [hc]
      have heq1 : (1 : Rat) - ((121417 : Rat) / (1000000 : Rat)) = ((878583 : Rat) / (1000000 : Rat)) := by grind only
      have heq2 : ((205493 : Rat) / (500000 : Rat)) - (0 : Rat) * ((1 : Rat) / (1 : Rat)) = ((205493 : Rat) / (500000 : Rat)) := by grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 527963 1000000 91 878583 1000000 30 205493 500000 61 (by decide) (by decide) (by decide) (by decide)
    · grind only
    · dsimp only [opt_r4_s1_cert]
      have heqB : (1 : Rat) = (1 : Rat) / (1 : Rat) := by grind only
      conv => lhs; rw [heqB]
      exact rat_pow_le_Bprime_of_nat 1 1 30 1001973 500000 91 121417 1000000 1 1 61 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlvl2 : LevelAdmissible 4 2 ((82917 : Rat) / (250000 : Rat)) ((105529 : Rat) / (12500 : Rat)) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl1 opt_r4_s2_cert
      (h := ((152667 : Rat) / (500000 : Rat))) (T := ((82917 : Rat) / (250000 : Rat))) (B' := ((105529 : Rat) / (12500 : Rat)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [opt_r4_s2_cert]; grind only
    · dsimp only [opt_r4_s2_cert]; grind only
    · grind only
    · dsimp only [opt_r4_s2_cert]
      have hc : (((2 - 1 : Nat) : Rat)) = (1 : Rat) := by exact_mod_cast rfl
      rw [hc]; grind only
    · grind only
    · dsimp only [opt_r4_s2_cert]; grind only
    · dsimp only [opt_r4_s2_cert]
      have hc : (((2 - 1 : Nat) : Rat)) = (1 : Rat) := by exact_mod_cast rfl
      rw [hc]
      have heq1 : ((527963 : Rat) / (1000000 : Rat)) - ((10359 : Rat) / (62500 : Rat)) = ((362219 : Rat) / (1000000 : Rat)) := by grind only
      have heq2 : ((142063 : Rat) / (250000 : Rat)) - (1 : Rat) * ((152667 : Rat) / (500000 : Rat)) = ((131459 : Rat) / (500000 : Rat)) := by grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 82917 250000 40 362219 1000000 29 131459 500000 11 (by decide) (by decide) (by decide) (by decide)
    · grind only
    · dsimp only [opt_r4_s2_cert]
      exact rat_pow_le_Bprime_of_nat 1001973 500000 29 105529 12500 40 10359 62500 152667 500000 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlvl3 : LevelAdmissible 4 3 ((10171 : Rat) / (62500 : Rat)) ((43955667 : Rat) / (1000000 : Rat)) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl2 opt_r4_s3_cert
      (h := ((60159 : Rat) / (250000 : Rat))) (T := ((10171 : Rat) / (62500 : Rat))) (B' := ((43955667 : Rat) / (1000000 : Rat)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [opt_r4_s3_cert]; grind only
    · dsimp only [opt_r4_s3_cert]; grind only
    · grind only
    · dsimp only [opt_r4_s3_cert]
      have hc : (((3 - 1 : Nat) : Rat)) = (2 : Rat) := by exact_mod_cast rfl
      rw [hc]; grind only
    · grind only
    · dsimp only [opt_r4_s3_cert]; grind only
    · dsimp only [opt_r4_s3_cert]
      have hc : (((3 - 1 : Nat) : Rat)) = (2 : Rat) := by exact_mod_cast rfl
      rw [hc]
      have heq1 : ((82917 : Rat) / (250000 : Rat)) - ((163827 : Rat) / (1000000 : Rat)) = ((167841 : Rat) / (1000000 : Rat)) := by grind only
      have heq2 : ((154251 : Rat) / (250000 : Rat)) - (2 : Rat) * ((60159 : Rat) / (250000 : Rat)) = ((33933 : Rat) / (250000 : Rat)) := by grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 10171 62500 55 167841 1000000 47 33933 250000 8 (by decide) (by decide) (by decide) (by decide)
    · grind only
    · dsimp only [opt_r4_s3_cert]
      exact rat_pow_le_Bprime_of_nat 105529 12500 47 43955667 1000000 55 163827 1000000 60159 250000 8 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlvl4 : LevelAdmissible 4 4 0 ((49699 : Rat) / (200 : Rat)) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl3 opt_r4_s4_cert
      (h := ((105013 : Rat) / (500000 : Rat))) (T := 0) (B' := ((49699 : Rat) / (200 : Rat)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [opt_r4_s4_cert]; grind only
    · dsimp only [opt_r4_s4_cert]; grind only
    · grind only
    · dsimp only [opt_r4_s4_cert]
      have hc : (((4 - 1 : Nat) : Rat)) = (3 : Rat) := by exact_mod_cast rfl
      rw [hc]; grind only
    · grind only
    · dsimp only [opt_r4_s4_cert]; grind only
    · rw [rat_zero_pow (by decide : 1 ≤ opt_r4_s4_cert.wn + opt_r4_s4_cert.wd)]
      dsimp only [opt_r4_s4_cert]
      have hc : (((4 - 1 : Nat) : Rat)) = (3 : Rat) := by exact_mod_cast rfl
      rw [hc]
      exact Rat.mul_nonneg (rat_pow_nonneg (by grind only) _) (rat_pow_nonneg (by grind only) _)
    · grind only
    · dsimp only [opt_r4_s4_cert]
      exact rat_pow_le_Bprime_of_nat 43955667 1000000 10 49699 200 11 10171 62500 105013 500000 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact diagonal_multicolor_of_level_r (num := 497) (den := 2) (by decide) hlvl4 (by grind only)

/-! ## Section 6: Section 8 Retained-Set Weighted Descent & $R(k, k) \le 3.499^k$ -/

/-- **Section 8, Step 1 (`sec8_admissible_pair1`, Kim–Liu line 980):**
    Both $(77/100, 539/2000) = (0.77, 0.2695)$ and $(539/2000, 77/100) = (0.2695, 0.77)$ are admissible. -/
theorem sec8_admissible_pair1 :
    AdmissiblePair ((77 : Rat) / 100) ((539 : Rat) / 2000) ∧
    AdmissiblePair ((539 : Rat) / 2000) ((77 : Rat) / 100) := by
  have hadm_77 : AdmissiblePair ((77 : Rat) / 100) ((539 : Rat) / 2000) := by
    have hes : AdmissiblePair sec8_pair1_cert.lam ((793 : Rat) / (1250 : Rat)) := by
      have h := admissible_erdos_szekeres (lam := ((457 : Rat) / (1250 : Rat))) (by grind only) (by grind only)
      have heq : (1 : Rat) - ((457 : Rat) / (1250 : Rat)) = ((793 : Rat) / (1250 : Rat)) := by grind only
      rw [heq] at h; exact h
    obtain ⟨p', C1_pow, hp'0, hp'1, hC1_ge, hCor⟩ := corollary_4_3_pair_bound sec8_pair1_cert hes
    change p' < (1461 : Rat) / 2000 at hp'1
    have hC1_ge1 : 1 ≤ C1_pow := by
      have hp := rat_pow_le_pow (by grind only) (by grind only : (1 : Rat) ≤ 3) (77)
      rw [rat_one_pow] at hp; exact Rat.le_trans hp hC1_ge
    refine lemma_4_6_degree_admissible (C := C1_pow)
      (by grind only) (by grind only) (by grind only) (by grind only) hC1_ge1 ?_
    intro N i j hi2 hj2 hN_bound G _ hblue_lt
    have hi1 : 1 ≤ i := by omega
    have hj1 : 1 ≤ j := by omega
    have hN_ge2 : 2 ≤ N := by
      exact Classical.byContradiction fun hlt2 => by
        have hN_le1 : (N : Rat) ≤ 1 := by exact_mod_cast (by omega : N ≤ 1)
        have hσ_lt1 : ((77 : Rat) / 100) ^ i < 1 := by
          have hp := rat_pow_lt_pow (by grind only) (by grind only : (77 : Rat) / 100 < 1) hi1
          rw [rat_one_pow] at hp; exact hp
        have hτ_le1 : ((539 : Rat) / 2000) ^ j ≤ 1 := rat_pow_le_one (by grind only) (by grind only) j
        have hm1 := rat_mul_le_mul hN_le1 (by grind only : ((77 : Rat) / 100) ^ i ≤ ((77 : Rat) / 100) ^ i)
          (nat_cast_nonneg N) (rat_pow_nonneg (by grind only) i)
        have hm2 := rat_mul_le_mul hm1 hτ_le1
          (Rat.mul_nonneg (nat_cast_nonneg N) (rat_pow_nonneg (by grind only) i)) (by grind only)
        grind only
    have hsum_d := graphRedDensity_add_compl hN_ge2 G
    have hdens_p' : p' ≤ graphRedDensity G := by grind only
    have hpow_N := Rat.le_trans (by
      have hp : (1 : Rat) ^ (76) ≤ C1_pow ^ (76) :=
        rat_pow_le_pow (by grind only) hC1_ge1 (76)
      rw [rat_one_pow] at hp
      have hm := rat_mul_le_mul_left hp (by grind only : 0 ≤ C1_pow)
      have heqC : C1_pow ^ (77) = C1_pow ^ 1 * C1_pow ^ (76) :=
        rat_pow_add C1_pow 1 (76)
      rw [rat_pow_one_eq] at heqC
      grind only : C1_pow ≤ C1_pow ^ (77))
      (rat_pow_le_pow (by grind only) hN_bound (77))
    rw [rat_mul_pow, rat_mul_pow,
        ← rat_pow_mul ((77 : Rat) / 100) i (77), Nat.mul_comm i (77),
        rat_pow_mul ((77 : Rat) / 100) (77) i,
        ← rat_pow_mul ((539 : Rat) / 2000) j (77), Nat.mul_comm j (77),
        rat_pow_mul ((539 : Rat) / 2000) (77) j] at hpow_N
    have hσ_step : ((77 : Rat) / 100) ^ (77) ≤ sec8_pair1_cert.lam ^ (20) :=
      rat_div_pow_le_of_nat 77 100 77 457 1250 20
        (by decide) (by decide) (by decide)
    have hτ_step : ((539 : Rat) / 2000) ^ (77) ≤
        ((793 : Rat) / (1250 : Rat)) ^ (20) * sec8_pair1_cert.mu ^ (57) :=
      rat_one_pow_le_two_pow_of_nat 539 2000 77
        793 1250 20 1 5 57
        (by decide) (by decide) (by decide) (by decide)
    have hσ_i : (((77 : Rat) / 100) ^ (77)) ^ i ≤ sec8_pair1_cert.lam ^ (20 * i) := by
      rw [rat_pow_mul sec8_pair1_cert.lam (20) i]
      exact rat_pow_le_pow (rat_pow_nonneg (by grind only) _) hσ_step i
    have hτ_j : (((539 : Rat) / 2000) ^ (77)) ^ j ≤ (((793 : Rat) / (1250 : Rat)) ^ (20) * sec8_pair1_cert.mu ^ (57)) ^ j :=
      rat_pow_le_pow (rat_pow_nonneg (by grind only) _) hτ_step j
    have hN_nn : (0 : Rat) ≤ (N : Rat) ^ (77) := rat_pow_nonneg (nat_cast_nonneg N) _
    have hm1 := rat_mul_le_mul_left hσ_i hN_nn
    have hm2 := rat_mul_le_mul hm1 hτ_j
      (Rat.mul_nonneg hN_nn (rat_pow_nonneg (rat_pow_nonneg (by grind only) _) i))
      (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg (by grind only) _)
        (rat_pow_nonneg (rat_le_of_lt sec8_pair1_cert.h_param.2.2.1) _)) j)
    exact hCor N i j hi1 hj1 (Rat.le_trans hpow_N hm2) G hdens_p'
  exact ⟨hadm_77, admissible_symm hadm_77⟩

/-- **Section 8, Step 2 (`sec8_admissible_sym_528`, Kim–Liu line 980):**
    The symmetric pair $(66/125, 66/125) = (0.528, 0.528)$ is admissible. -/
theorem sec8_admissible_sym_528 : AdmissiblePair ((66 : Rat) / 125) ((66 : Rat) / 125) := by
  have hadm_2695_77 : AdmissiblePair ((539 : Rat) / 2000) ((77 : Rat) / 100) := sec8_admissible_pair1.2
  rcases sec8_admissible_pair1.2 with ⟨_, _, _, _, C0, hC0_1, hRam0⟩
  have hC1_ex : ∃ C1 : Rat, 1 ≤ C1 ∧
      ∀ (N i j : Nat), 1 ≤ i → 1 ≤ j → 14 * j ≤ 25 * i → 10 * i ≤ 7 * j →
        C1 ≤ (N : Rat) * ((66 : Rat) / 125) ^ i * ((66 : Rat) / 125) ^ j →
        ∀ G : SimpleGraph N, HasClique G i ∨ HasClique G.compl j := by
    refine sym_cone_two_color_split sec8_sym_c1_red sec8_sym_c1_blue (ν_in := (77 : Rat) / 100) (s := (66 : Rat) / 125) (p_split := ((2 : Rat) / (5 : Rat)))
      (admissible_mono_left sec8_sym_c1_red.h_param.2.2.2.2.1 (by dsimp only [sec8_sym_c1_red]; grind only) hadm_2695_77)
      (admissible_mono_left sec8_sym_c1_blue.h_param.2.2.2.2.1 (by dsimp only [sec8_sym_c1_blue]; grind only) hadm_2695_77)
      (by grind only) (by grind only)
      (by dsimp only [sec8_sym_c1_red]; grind only)
      (by dsimp only [sec8_sym_c1_blue]; grind only)
      (an := 14) (ad := 25) (bn := 7) (bd := 10) (by decide) ?_ ?_ ?_ ?_
    · dsimp only [sec8_sym_c1_red]
      rw [← rat_pow_mul ((66 : Rat) / 125) 6 14, ← rat_pow_mul ((66 : Rat) / 125) 6 25, ← rat_pow_mul ((539 : Rat) / (2000 : Rat)) 5 14, rat_mul_pow (((77 : Rat) / 100) ^ 5) (((27 : Rat) / (50 : Rat)) ^ 1) 25, ← rat_pow_mul ((77 : Rat) / 100) 5 25, ← rat_pow_mul ((27 : Rat) / (50 : Rat)) 1 25, rat_mul_three_assoc]
      exact rat_two_pow_le_three_pow_of_nat 66 125 84 66 125 150 539 2000 70 77 100 125 27 50 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [sec8_sym_c1_red]
      rw [← rat_pow_mul ((66 : Rat) / 125) 6 7, ← rat_pow_mul ((66 : Rat) / 125) 6 10, ← rat_pow_mul ((539 : Rat) / (2000 : Rat)) 5 7, rat_mul_pow (((77 : Rat) / 100) ^ 5) (((27 : Rat) / (50 : Rat)) ^ 1) 10, ← rat_pow_mul ((77 : Rat) / 100) 5 10, ← rat_pow_mul ((27 : Rat) / (50 : Rat)) 1 10, rat_mul_three_assoc]
      exact rat_two_pow_le_three_pow_of_nat 66 125 42 66 125 60 539 2000 35 77 100 50 27 50 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [sec8_sym_c1_blue]
      rw [← rat_pow_mul ((66 : Rat) / 125) 7 14, ← rat_pow_mul ((66 : Rat) / 125) 7 25, ← rat_pow_mul ((539 : Rat) / (2000 : Rat)) 4 25, rat_mul_pow (((77 : Rat) / 100) ^ 4) (((51 : Rat) / (100 : Rat)) ^ 3) 14, ← rat_pow_mul ((77 : Rat) / 100) 4 14, ← rat_pow_mul ((51 : Rat) / (100 : Rat)) 3 14]
      exact rat_two_pow_le_three_pow_of_nat 66 125 98 66 125 175 77 100 56 51 100 42 539 2000 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [sec8_sym_c1_blue]
      rw [← rat_pow_mul ((66 : Rat) / 125) 7 7, ← rat_pow_mul ((66 : Rat) / 125) 7 10, ← rat_pow_mul ((539 : Rat) / (2000 : Rat)) 4 10, rat_mul_pow (((77 : Rat) / 100) ^ 4) (((51 : Rat) / (100 : Rat)) ^ 3) 7, ← rat_pow_mul ((77 : Rat) / 100) 4 7, ← rat_pow_mul ((51 : Rat) / (100 : Rat)) 3 7]
      exact rat_two_pow_le_three_pow_of_nat 66 125 49 66 125 70 77 100 28 51 100 21 539 2000 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨C1, hC1_1, hCone1⟩ := hC1_ex
  have hC2_ex : ∃ C2 : Rat, 1 ≤ C2 ∧
      ∀ (N i j : Nat), 1 ≤ i → 1 ≤ j → 7 * j ≤ 10 * i → 20 * i ≤ 17 * j →
        C2 ≤ (N : Rat) * ((66 : Rat) / 125) ^ i * ((66 : Rat) / 125) ^ j →
        ∀ G : SimpleGraph N, HasClique G i ∨ HasClique G.compl j := by
    refine sym_cone_two_color_split sec8_sym_c2_red sec8_sym_c2_blue (ν_in := (77 : Rat) / 100) (s := (66 : Rat) / 125) (p_split := ((23 : Rat) / (50 : Rat)))
      (admissible_mono_left sec8_sym_c2_red.h_param.2.2.2.2.1 (by dsimp only [sec8_sym_c2_red]; grind only) hadm_2695_77)
      (admissible_mono_left sec8_sym_c2_blue.h_param.2.2.2.2.1 (by dsimp only [sec8_sym_c2_blue]; grind only) hadm_2695_77)
      (by grind only) (by grind only)
      (by dsimp only [sec8_sym_c2_red]; grind only)
      (by dsimp only [sec8_sym_c2_blue]; grind only)
      (an := 7) (ad := 10) (bn := 17) (bd := 20) (by decide) ?_ ?_ ?_ ?_
    · dsimp only [sec8_sym_c2_red]
      rw [← rat_pow_mul ((66 : Rat) / 125) 4 7, ← rat_pow_mul ((66 : Rat) / 125) 4 10, ← rat_pow_mul ((539 : Rat) / (2000 : Rat)) 3 7, rat_mul_pow (((77 : Rat) / 100) ^ 3) (((11 : Rat) / (20 : Rat)) ^ 1) 10, ← rat_pow_mul ((77 : Rat) / 100) 3 10, ← rat_pow_mul ((11 : Rat) / (20 : Rat)) 1 10, rat_mul_three_assoc]
      exact rat_two_pow_le_three_pow_of_nat 66 125 28 66 125 40 539 2000 21 77 100 30 11 20 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [sec8_sym_c2_red]
      rw [← rat_pow_mul ((66 : Rat) / 125) 4 17, ← rat_pow_mul ((66 : Rat) / 125) 4 20, ← rat_pow_mul ((539 : Rat) / (2000 : Rat)) 3 17, rat_mul_pow (((77 : Rat) / 100) ^ 3) (((11 : Rat) / (20 : Rat)) ^ 1) 20, ← rat_pow_mul ((77 : Rat) / 100) 3 20, ← rat_pow_mul ((11 : Rat) / (20 : Rat)) 1 20, rat_mul_three_assoc]
      exact rat_two_pow_le_three_pow_of_nat 66 125 68 66 125 80 539 2000 51 77 100 60 11 20 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [sec8_sym_c2_blue]
      rw [← rat_pow_mul ((66 : Rat) / 125) 7 7, ← rat_pow_mul ((66 : Rat) / 125) 7 10, ← rat_pow_mul ((26909 : Rat) / (100000 : Rat)) 4 10, rat_mul_pow (((77 : Rat) / 100) ^ 4) (((47 : Rat) / (100 : Rat)) ^ 3) 7, ← rat_pow_mul ((77 : Rat) / 100) 4 7, ← rat_pow_mul ((47 : Rat) / (100 : Rat)) 3 7]
      exact rat_two_pow_le_three_pow_of_nat 66 125 49 66 125 70 77 100 28 47 100 21 26909 100000 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [sec8_sym_c2_blue]
      rw [← rat_pow_mul ((66 : Rat) / 125) 7 17, ← rat_pow_mul ((66 : Rat) / 125) 7 20, ← rat_pow_mul ((26909 : Rat) / (100000 : Rat)) 4 20, rat_mul_pow (((77 : Rat) / 100) ^ 4) (((47 : Rat) / (100 : Rat)) ^ 3) 17, ← rat_pow_mul ((77 : Rat) / 100) 4 17, ← rat_pow_mul ((47 : Rat) / (100 : Rat)) 3 17]
      exact rat_two_pow_le_three_pow_of_nat 66 125 119 66 125 140 77 100 68 47 100 51 26909 100000 80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨C2, hC2_1, hCone2⟩ := hC2_ex
  have hC3_ex : ∃ C3 : Rat, 1 ≤ C3 ∧
      ∀ (N i j : Nat), 1 ≤ i → 1 ≤ j → 17 * j ≤ 20 * i → 1 * i ≤ 1 * j →
        C3 ≤ (N : Rat) * ((66 : Rat) / 125) ^ i * ((66 : Rat) / 125) ^ j →
        ∀ G : SimpleGraph N, HasClique G i ∨ HasClique G.compl j := by
    refine sym_cone_two_color_split sec8_sym_c3_red sec8_sym_c3_blue (ν_in := (77 : Rat) / 100) (s := (66 : Rat) / 125) (p_split := ((49 : Rat) / (100 : Rat)))
      (admissible_mono_left sec8_sym_c3_red.h_param.2.2.2.2.1 (by dsimp only [sec8_sym_c3_red]; grind only) hadm_2695_77)
      (admissible_mono_left sec8_sym_c3_blue.h_param.2.2.2.2.1 (by dsimp only [sec8_sym_c3_blue]; grind only) hadm_2695_77)
      (by grind only) (by grind only)
      (by dsimp only [sec8_sym_c3_red]; grind only)
      (by dsimp only [sec8_sym_c3_blue]; grind only)
      (an := 17) (ad := 20) (bn := 1) (bd := 1) (by decide) ?_ ?_ ?_ ?_
    · dsimp only [sec8_sym_c3_red]
      rw [← rat_pow_mul ((66 : Rat) / 125) 3 17, ← rat_pow_mul ((66 : Rat) / 125) 3 20, ← rat_pow_mul ((5361 : Rat) / (20000 : Rat)) 2 17, rat_mul_pow (((77 : Rat) / 100) ^ 2) (((51 : Rat) / (100 : Rat)) ^ 1) 20, ← rat_pow_mul ((77 : Rat) / 100) 2 20, ← rat_pow_mul ((51 : Rat) / (100 : Rat)) 1 20, rat_mul_three_assoc]
      exact rat_two_pow_le_three_pow_of_nat 66 125 51 66 125 60 5361 20000 34 77 100 40 51 100 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [sec8_sym_c3_red]
      rw [← rat_pow_mul ((66 : Rat) / 125) 3 1, ← rat_pow_mul ((5361 : Rat) / (20000 : Rat)) 2 1, rat_mul_pow (((77 : Rat) / 100) ^ 2) (((51 : Rat) / (100 : Rat)) ^ 1) 1, ← rat_pow_mul ((77 : Rat) / 100) 2 1, ← rat_pow_mul ((51 : Rat) / (100 : Rat)) 1 1, rat_mul_three_assoc]
      exact rat_two_pow_le_three_pow_of_nat 66 125 3 66 125 3 5361 20000 2 77 100 2 51 100 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [sec8_sym_c3_blue]
      rw [← rat_pow_mul ((66 : Rat) / 125) 7 17, ← rat_pow_mul ((66 : Rat) / 125) 7 20, ← rat_pow_mul ((26679 : Rat) / (100000 : Rat)) 4 20, rat_mul_pow (((77 : Rat) / 100) ^ 4) (((11 : Rat) / (25 : Rat)) ^ 3) 17, ← rat_pow_mul ((77 : Rat) / 100) 4 17, ← rat_pow_mul ((11 : Rat) / (25 : Rat)) 3 17]
      exact rat_two_pow_le_three_pow_of_nat 66 125 119 66 125 140 77 100 68 11 25 51 26679 100000 80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · dsimp only [sec8_sym_c3_blue]
      rw [← rat_pow_mul ((66 : Rat) / 125) 7 1, ← rat_pow_mul ((26679 : Rat) / (100000 : Rat)) 4 1, rat_mul_pow (((77 : Rat) / 100) ^ 4) (((11 : Rat) / (25 : Rat)) ^ 3) 1, ← rat_pow_mul ((77 : Rat) / 100) 4 1, ← rat_pow_mul ((11 : Rat) / (25 : Rat)) 3 1]
      exact rat_two_pow_le_three_pow_of_nat 66 125 7 66 125 7 77 100 4 11 25 3 26679 100000 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨C3, hC3_1, hCone3⟩ := hC3_ex
  have half : ∀ (N i j : Nat), 1 ≤ i → 1 ≤ j → i ≤ j →
      (C0 + C1 + C2 + C3) ≤ (N : Rat) * ((66 : Rat) / 125) ^ i * ((66 : Rat) / 125) ^ j →
      ∀ G : SimpleGraph N, HasClique G i ∨ HasClique G.compl j := by
    intro N i j hi hj hij hN G
    by_cases hc0 : 25 * i ≤ 14 * j
    · have hcone0 := rat_pow_cone_le (A := (66 : Rat) / 125) (B := (66 : Rat) / 125)
        (C := (539 : Rat) / 2000) (D := (77 : Rat) / 100)
        (by grind only) (by grind only) (by grind only) (by grind only)
        (an := 0) (ad := 1) (bn := 14) (bd := 25) (by decide)
        (by simp [Rat.pow_zero]; grind only)
        (rat_two_pow_le_two_pow_of_nat 66 125 14 66 125 25 539 2000 14 77 100 25 (by decide) (by decide) (by decide) (by decide) (by decide))
        (by omega) hc0
      have hm := rat_mul_le_mul_left hcone0 (nat_cast_nonneg N)
      rw [rat_mul_three_assoc, rat_mul_three_assoc] at hm
      exact hRam0 N i j hi hj (Rat.le_trans (by grind only : C0 ≤ C0 + C1 + C2 + C3) (Rat.le_trans hN hm)) G
    · by_cases hc1 : 10 * i ≤ 7 * j
      · exact hCone1 N i j hi hj (by omega) hc1 (by grind only) G
      · by_cases hc2 : 20 * i ≤ 17 * j
        · exact hCone2 N i j hi hj (by omega) hc2 (by grind only) G
        · exact hCone3 N i j hi hj (by omega) (by omega) (by grind only) G
  refine ⟨by grind only, by grind only, by grind only, by grind only, C0 + C1 + C2 + C3, by grind only, ?_⟩
  intro N i j hi hj hN G
  by_cases hij : i ≤ j
  · exact half N i j hi hj hij hN G
  · rw [rat_mul_three_swap23] at hN
    cases half N j i hj hi (by omega) hN G.compl with
    | inl hB => exact Or.inr hB
    | inr hR => exact Or.inl (hasClique_compl_compl hR)

/-! ### Certified Multi-Stage Retained-Set Schedules for `(781/1000, 539/2000)` -/

private def MidConeRunProp (an ad bn bd : Nat) : Prop :=
  ∃ C_req : Rat, 1 ≤ C_req ∧
    ∀ {N i j : Nat} (G : SimpleGraph N) (X_0 Y : Fin N → Bool) {L_0 : Rat},
      1 ≤ i → 1 ≤ j →
      an * j ≤ ad * i → bd * i ≤ bn * j →
      DisjointMask X_0 Y →
      1 ≤ maskCard Y →
      (N : Rat) / 3 ≤ ((maskCard Y : Nat) : Rat) →
      (∀ X' : Fin N → Bool, SubMask X' X_0 → 1 ≤ maskCard X' →
        ((73 : Rat) / 100) ≤ bipRedDensity G X' Y) →
      0 < L_0 → L_0 ≤ ((maskCard X_0 : Nat) : Rat) →
      (((1 : Rat) / 4) ^ 25) * (N : Rat) ^ 25 * ((1 : Rat) / (1 : Rat)) ^ j ≤ L_0 ^ 25 →
      (HasCliqueIn G.compl X_0 (j - stepAt25 0 j) → HasClique G.compl j) →
      C_req ≤ (N : Rat) * ((781 : Rat) / 1000) ^ i * ((539 : Rat) / 2000) ^ j →
      HasClique G i ∨ HasClique G.compl j

private theorem merge_mid_cone_runs {an ad mn md bn bd : Nat}
    (h1 : MidConeRunProp an ad mn md)
    (h2 : MidConeRunProp mn md bn bd) :
    MidConeRunProp an ad bn bd := by
  obtain ⟨C1, hC1, hR1⟩ := h1
  obtain ⟨C2, hC2, hR2⟩ := h2
  refine ⟨C1 + C2, by grind only, ?_⟩
  intro N i j G X_0 Y L_0 hi hj hlo hhi hdisj hY1 hY3 hmin hL0 hLcard hL25 hcont hN
  by_cases hmid : md * i ≤ mn * j
  · exact hR1 G X_0 Y hi hj hlo hmid hdisj hY1 hY3 hmin hL0 hLcard hL25 hcont (by grind only)
  · exact hR2 G X_0 Y hi hj (by omega) hhi hdisj hY1 hY3 hmin hL0 hLcard hL25 hcont (by grind only)

private theorem sec8_cone_run_1 : MidConeRunProp 12 7 2 1 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.finish sec8_end_cert_1 ((1 : Rat) / (1 : Rat)) ((11 : Rat) / (50 : Rat))
      (by decide) (by rfl) (by dsimp only [sec8_end_cert_1]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 11 50 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_1]
        exact rat_div_pow_le_of_nat 11 50 25 11 50 25 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_1]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 12, ← rat_pow_mul ((539 : Rat) / 2000) 7 7, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 12, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((11 : Rat) / (50 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 7, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((11 : Rat) / (50 : Rat)) ^ 2) 7, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 7, ← rat_pow_mul ((11 : Rat) / (50 : Rat)) 2 7, ← rat_pow_mul ((66 : Rat) / 125) 5 7, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 84 539 2000 49 66 125 60 1 1 14 11 50 14 66 125 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_1]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 2, ← rat_pow_mul ((539 : Rat) / 2000) 7 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 2, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((11 : Rat) / (50 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 1, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((11 : Rat) / (50 : Rat)) ^ 2) 1, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 1, ← rat_pow_mul ((11 : Rat) / (50 : Rat)) 2 1, ← rat_pow_mul ((66 : Rat) / 125) 5 1, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 14 539 2000 7 66 125 10 1 1 2 11 50 2 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_2 : MidConeRunProp 2 1 11 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.finish sec8_end_cert_2 ((1 : Rat) / (1 : Rat)) ((13 : Rat) / (50 : Rat))
      (by decide) (by rfl) (by dsimp only [sec8_end_cert_2]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 13 50 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_2]
        exact rat_div_pow_le_of_nat 13 50 25 13 50 25 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_2]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 2, ← rat_pow_mul ((539 : Rat) / 2000) 7 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 2, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((13 : Rat) / (50 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 1, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((13 : Rat) / (50 : Rat)) ^ 2) 1, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 1, ← rat_pow_mul ((13 : Rat) / (50 : Rat)) 2 1, ← rat_pow_mul ((66 : Rat) / 125) 5 1, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 14 539 2000 7 66 125 10 1 1 2 13 50 2 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_2]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 11, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 11, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((13 : Rat) / (50 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 5, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((13 : Rat) / (50 : Rat)) ^ 2) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, ← rat_pow_mul ((13 : Rat) / (50 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 5 5, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 77 539 2000 35 66 125 55 1 1 10 13 50 10 66 125 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_3 : MidConeRunProp 11 5 12 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.finish sec8_end_cert_3 ((1 : Rat) / (1 : Rat)) ((3 : Rat) / (10 : Rat))
      (by decide) (by rfl) (by dsimp only [sec8_end_cert_3]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 3 10 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_3]
        exact rat_div_pow_le_of_nat 3 10 25 3 10 25 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 11, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 11, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((3 : Rat) / (10 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 5, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((3 : Rat) / (10 : Rat)) ^ 2) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, ← rat_pow_mul ((3 : Rat) / (10 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 5 5, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 77 539 2000 35 66 125 55 1 1 10 3 10 10 66 125 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 12, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 12, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((3 : Rat) / (10 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 5, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((3 : Rat) / (10 : Rat)) ^ 2) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, ← rat_pow_mul ((3 : Rat) / (10 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 5 5, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 84 539 2000 35 66 125 60 1 1 10 3 10 10 66 125 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_4 : MidConeRunProp 12 5 13 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.finish sec8_end_cert_4 ((1 : Rat) / (1 : Rat)) ((17 : Rat) / (50 : Rat))
      (by decide) (by rfl) (by dsimp only [sec8_end_cert_4]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 17 50 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_4]
        exact rat_div_pow_le_of_nat 17 50 25 17 50 25 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 12, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 12, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((17 : Rat) / (50 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 5, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((17 : Rat) / (50 : Rat)) ^ 2) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, ← rat_pow_mul ((17 : Rat) / (50 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 5 5, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 84 539 2000 35 66 125 60 1 1 10 17 50 10 66 125 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 13, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 13, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((17 : Rat) / (50 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 5, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((17 : Rat) / (50 : Rat)) ^ 2) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, ← rat_pow_mul ((17 : Rat) / (50 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 5 5, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 91 539 2000 35 66 125 65 1 1 10 17 50 10 66 125 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_5 : MidConeRunProp 13 5 27 10 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.finish sec8_end_cert_5 ((1 : Rat) / (1 : Rat)) ((19 : Rat) / (50 : Rat))
      (by decide) (by rfl) (by dsimp only [sec8_end_cert_5]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 19 50 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_5]
        exact rat_div_pow_le_of_nat 19 50 25 19 50 25 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 13, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 13, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((19 : Rat) / (50 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 5, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((19 : Rat) / (50 : Rat)) ^ 2) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, ← rat_pow_mul ((19 : Rat) / (50 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 5 5, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 91 539 2000 35 66 125 65 1 1 10 19 50 10 66 125 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 7 27, ← rat_pow_mul ((539 : Rat) / 2000) 7 10, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 27, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2 * ((19 : Rat) / (50 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 5) 10, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) (((19 : Rat) / (50 : Rat)) ^ 2) 10, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 10, ← rat_pow_mul ((19 : Rat) / (50 : Rat)) 2 10, ← rat_pow_mul ((66 : Rat) / 125) 5 10, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 189 539 2000 70 66 125 135 1 1 20 19 50 20 66 125 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_6 : MidConeRunProp 27 10 3 1 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.finish sec8_end_cert_6 ((1 : Rat) / (1 : Rat)) ((3 : Rat) / (10 : Rat))
      (by decide) (by rfl) (by dsimp only [sec8_end_cert_6]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 3 10 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_6]
        exact rat_div_pow_le_of_nat 3 10 25 3 10 25 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_6]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 8 27, ← rat_pow_mul ((539 : Rat) / 2000) 8 10, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 27, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3 * ((3 : Rat) / (10 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 5) 10, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) (((3 : Rat) / (10 : Rat)) ^ 3) 10, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 10, ← rat_pow_mul ((3 : Rat) / (10 : Rat)) 3 10, ← rat_pow_mul ((66 : Rat) / 125) 5 10, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 216 539 2000 80 66 125 135 1 1 30 3 10 30 66 125 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_6]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 8 3, ← rat_pow_mul ((539 : Rat) / 2000) 8 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 5 3, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3 * ((3 : Rat) / (10 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 5) 1, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) (((3 : Rat) / (10 : Rat)) ^ 3) 1, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 1, ← rat_pow_mul ((3 : Rat) / (10 : Rat)) 3 1, ← rat_pow_mul ((66 : Rat) / 125) 5 1, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 24 539 2000 8 66 125 15 1 1 3 3 10 3 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_7 : MidConeRunProp 3 1 16 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.finish sec8_end_cert_7 ((1 : Rat) / (1 : Rat)) ((17 : Rat) / (50 : Rat))
      (by decide) (by rfl) (by dsimp only [sec8_end_cert_7]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 17 50 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_7]
        exact rat_div_pow_le_of_nat 17 50 25 17 50 25 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_7]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 8 3, ← rat_pow_mul ((539 : Rat) / 2000) 8 1, ← rat_pow_mul ((5267 : Rat) / (10000 : Rat)) 5 3, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3 * ((17 : Rat) / (50 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 5) 1, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) (((17 : Rat) / (50 : Rat)) ^ 3) 1, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 1, ← rat_pow_mul ((17 : Rat) / (50 : Rat)) 3 1, ← rat_pow_mul ((66 : Rat) / 125) 5 1, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 24 539 2000 8 5267 10000 15 1 1 3 17 50 3 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_7]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 8 16, ← rat_pow_mul ((539 : Rat) / 2000) 8 5, ← rat_pow_mul ((5267 : Rat) / (10000 : Rat)) 5 16, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3 * ((17 : Rat) / (50 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 5) 5, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) (((17 : Rat) / (50 : Rat)) ^ 3) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 5, ← rat_pow_mul ((17 : Rat) / (50 : Rat)) 3 5, ← rat_pow_mul ((66 : Rat) / 125) 5 5, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 128 539 2000 40 5267 10000 80 1 1 15 17 50 15 66 125 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_8 : MidConeRunProp 16 5 17 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.finish sec8_end_cert_8 ((1 : Rat) / (1 : Rat)) ((11 : Rat) / (50 : Rat))
      (by decide) (by rfl) (by dsimp only [sec8_end_cert_8]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 11 50 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_8]
        exact rat_div_pow_le_of_nat 11 50 25 11 50 25 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_8]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 16, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((507 : Rat) / (1000 : Rat)) 4 16, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 5 * ((11 : Rat) / (50 : Rat)) ^ 5) (((66 : Rat) / 125) ^ 4) 5, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 5) (((11 : Rat) / (50 : Rat)) ^ 5) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 5 5, ← rat_pow_mul ((11 : Rat) / (50 : Rat)) 5 5, ← rat_pow_mul ((66 : Rat) / 125) 4 5, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 144 539 2000 45 507 1000 64 1 1 25 11 50 25 66 125 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_end_cert_8]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 17, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((507 : Rat) / (1000 : Rat)) 4 17, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 5 * ((11 : Rat) / (50 : Rat)) ^ 5) (((66 : Rat) / 125) ^ 4) 5, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 5) (((11 : Rat) / (50 : Rat)) ^ 5) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 5 5, ← rat_pow_mul ((11 : Rat) / (50 : Rat)) 5 5, ← rat_pow_mul ((66 : Rat) / 125) 4 5, rat_mul_four_assoc]
        exact rat_two_pow_le_four_pow_of_nat 781 1000 153 539 2000 45 507 1000 68 1 1 25 11 50 25 66 125 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_9 : MidConeRunProp 17 5 18 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_1 ((1299 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((947513 : Rat) / (1000000 : Rat)) ((429 : Rat) / (3125 : Rat)) ((37157 : Rat) / (250000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_1]; grind only)
      (rat_div_pos_of_nat 1299 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_1]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 947513 1000000 (by decide) (by decide))
      (rat_div_pos_of_nat 429 3125 (by decide) (by decide))
      (rat_div_pos_of_nat 37157 250000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) = ((1299 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 947513 1000000 25 1299 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_1]
        exact rat_div_pow_le_mul_pow_of_nat 429 3125 25 66 125 1 13 50 1 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_1]
        exact rat_div_pow_le_mul_pow_of_nat 37157 250000 25 66 125 1 13 50 1 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_1]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 17, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((1031 : Rat) / (2000 : Rat)) 1 17, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) ((429 : Rat) / (3125 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 34 539 2000 10 1031 2000 17 1 1 10 429 3125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_1]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((1031 : Rat) / (2000 : Rat)) 1 18, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) ((429 : Rat) / (3125 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 1031 2000 18 1 1 10 429 3125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_1]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 17, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((1031 : Rat) / (2000 : Rat)) 1 17, rat_mul_pow (((947513 : Rat) / (1000000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((947513 : Rat) / (1000000 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 34 539 2000 10 1031 2000 17 947513 1000000 10 37157 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_1]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((1031 : Rat) / (2000 : Rat)) 1 18, rat_mul_pow (((947513 : Rat) / (1000000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((947513 : Rat) / (1000000 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 1031 2000 18 947513 1000000 10 37157 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_3 ((1199 : Rat) / (5000 : Rat)) ((947513 : Rat) / (1000000 : Rat)) ((89491 : Rat) / (100000 : Rat)) ((37157 : Rat) / (250000 : Rat)) ((32183 : Rat) / (200000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_3]; grind only)
        (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_3]; grind only)
        (rat_div_pos_of_nat 947513 1000000 (by decide) (by decide))
        (rat_div_pos_of_nat 89491 100000 (by decide) (by decide))
        (rat_div_pos_of_nat 37157 250000 (by decide) (by decide))
        (rat_div_pos_of_nat 32183 200000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) = ((1299 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 947513 1000000 25 1299 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1557501 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 89491 100000 25 1557501 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          exact rat_div_pow_le_mul_pow_of_nat 37157 250000 25 66 125 1 13 50 1 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          exact rat_div_pow_le_mul_pow_of_nat 32183 200000 25 66 125 1 13 50 1 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 2 17, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 17, rat_mul_pow (((947513 : Rat) / (1000000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((947513 : Rat) / (1000000 : Rat)) 2 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 34 539 2000 10 66 125 17 947513 1000000 10 37157 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 18, rat_mul_pow (((947513 : Rat) / (1000000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((947513 : Rat) / (1000000 : Rat)) 2 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 66 125 18 947513 1000000 10 37157 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 2 17, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 17, rat_mul_pow (((89491 : Rat) / (100000 : Rat)) ^ 2) ((32183 : Rat) / (200000 : Rat)) 5, ← rat_pow_mul ((89491 : Rat) / (100000 : Rat)) 2 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 34 539 2000 10 66 125 17 89491 100000 10 32183 200000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 18, rat_mul_pow (((89491 : Rat) / (100000 : Rat)) ^ 2) ((32183 : Rat) / (200000 : Rat)) 5, ← rat_pow_mul ((89491 : Rat) / (100000 : Rat)) 2 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 66 125 18 89491 100000 10 32183 200000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_3 ((1199 : Rat) / (5000 : Rat)) ((89491 : Rat) / (100000 : Rat)) ((845227 : Rat) / (1000000 : Rat)) ((32183 : Rat) / (200000 : Rat)) ((87109 : Rat) / (500000 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_3]; grind only)
          (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_3]; grind only)
          (rat_div_pos_of_nat 89491 100000 (by decide) (by decide))
          (rat_div_pos_of_nat 845227 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 32183 200000 (by decide) (by decide))
          (rat_div_pos_of_nat 87109 500000 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1557501 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 89491 100000 25 1557501 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1867443699 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 845227 1000000 25 1867443699 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_3]
            exact rat_div_pow_le_mul_pow_of_nat 32183 200000 25 66 125 1 13 50 1 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_3]
            exact rat_div_pow_le_mul_pow_of_nat 87109 500000 25 66 125 1 13 50 1 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_3]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 2 17, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 17, rat_mul_pow (((89491 : Rat) / (100000 : Rat)) ^ 2) ((32183 : Rat) / (200000 : Rat)) 5, ← rat_pow_mul ((89491 : Rat) / (100000 : Rat)) 2 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 34 539 2000 10 66 125 17 89491 100000 10 32183 200000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_3]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 18, rat_mul_pow (((89491 : Rat) / (100000 : Rat)) ^ 2) ((32183 : Rat) / (200000 : Rat)) 5, ← rat_pow_mul ((89491 : Rat) / (100000 : Rat)) 2 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 66 125 18 89491 100000 10 32183 200000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_3]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 2 17, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 17, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 2) ((87109 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((845227 : Rat) / (1000000 : Rat)) 2 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 34 539 2000 10 66 125 17 845227 1000000 10 87109 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_3]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 18, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 2) ((87109 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((845227 : Rat) / (1000000 : Rat)) 2 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 66 125 18 845227 1000000 10 87109 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.step sec8_dense_cert_4 ((1199 : Rat) / (5000 : Rat)) ((845227 : Rat) / (1000000 : Rat)) ((399151 : Rat) / (500000 : Rat)) ((67 : Rat) / (500000 : Rat)) ((101 : Rat) / (500000 : Rat))
            (by decide) (by dsimp only [sec8_dense_cert_4]; grind only)
            (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
            (by dsimp only [sec8_dense_cert_4]; grind only)
            (rat_div_pos_of_nat 845227 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 399151 500000 (by decide) (by decide))
            (rat_div_pos_of_nat 67 500000 (by decide) (by decide))
            (rat_div_pos_of_nat 101 500000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1867443699 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 845227 1000000 25 1867443699 125000000000 (by decide) (by decide) (by decide))
            (by
              have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((2239064995101 : Rat) / (625000000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 399151 500000 25 2239064995101 625000000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_4]
              exact rat_div_pow_le_mul_pow_of_nat 67 500000 25 66 125 4 11 50 5 22 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_4]
              exact rat_div_pow_le_mul_pow_of_nat 101 500000 25 66 125 4 11 50 5 21 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_4]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 9 17, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 17, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 9) ((67 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((845227 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 153 539 2000 45 66 125 68 845227 1000000 45 67 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_4]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 9 18, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 18, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 9) ((67 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((845227 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 162 539 2000 45 66 125 72 845227 1000000 45 67 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_4]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 9 17, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 17, rat_mul_pow (((399151 : Rat) / (500000 : Rat)) ^ 9) ((101 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((399151 : Rat) / (500000 : Rat)) 9 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 153 539 2000 45 66 125 68 399151 500000 45 101 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_4]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 9 18, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 18, rat_mul_pow (((399151 : Rat) / (500000 : Rat)) ^ 9) ((101 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((399151 : Rat) / (500000 : Rat)) 9 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 162 539 2000 45 66 125 72 399151 500000 45 101 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (ConeSchedule.finish sec8_end_cert_9 ((399151 : Rat) / (500000 : Rat)) ((9473 : Rat) / (40000 : Rat))
              (by decide) (by rfl) (by dsimp only [sec8_end_cert_9]; grind only)
              (rat_div_pos_of_nat 399151 500000 (by decide) (by decide))
              (rat_div_pos_of_nat 9473 40000 (by decide) (by decide))
              (by
                have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((2239064995101 : Rat) / (625000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 399151 500000 25 2239064995101 625000000000000 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_end_cert_9]
                exact rat_div_pow_le_of_nat 9473 40000 25 9 50 21 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_end_cert_9]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 17, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((1037 : Rat) / (2000 : Rat)) 2 17, rat_mul_pow (((399151 : Rat) / (500000 : Rat)) ^ 3 * ((9473 : Rat) / (40000 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 2) 5, rat_mul_pow (((399151 : Rat) / (500000 : Rat)) ^ 3) (((9473 : Rat) / (40000 : Rat)) ^ 3) 5, ← rat_pow_mul ((399151 : Rat) / (500000 : Rat)) 3 5, ← rat_pow_mul ((9473 : Rat) / (40000 : Rat)) 3 5, ← rat_pow_mul ((66 : Rat) / 125) 2 5, rat_mul_four_assoc]
                exact rat_two_pow_le_four_pow_of_nat 781 1000 85 539 2000 25 1037 2000 34 399151 500000 15 9473 40000 15 66 125 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_end_cert_9]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 18, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((1037 : Rat) / (2000 : Rat)) 2 18, rat_mul_pow (((399151 : Rat) / (500000 : Rat)) ^ 3 * ((9473 : Rat) / (40000 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 2) 5, rat_mul_pow (((399151 : Rat) / (500000 : Rat)) ^ 3) (((9473 : Rat) / (40000 : Rat)) ^ 3) 5, ← rat_pow_mul ((399151 : Rat) / (500000 : Rat)) 3 5, ← rat_pow_mul ((9473 : Rat) / (40000 : Rat)) 3 5, ← rat_pow_mul ((66 : Rat) / 125) 2 5, rat_mul_four_assoc]
                exact rat_two_pow_le_four_pow_of_nat 781 1000 90 539 2000 25 1037 2000 36 399151 500000 15 9473 40000 15 66 125 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_10 : MidConeRunProp 18 5 19 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_3 ((1199 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((429 : Rat) / (3125 : Rat)) ((37157 : Rat) / (250000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_3]; grind only)
      (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_3]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
      (rat_div_pos_of_nat 429 3125 (by decide) (by decide))
      (rat_div_pos_of_nat 37157 250000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        exact rat_div_pow_le_mul_pow_of_nat 429 3125 25 66 125 1 13 50 1 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        exact rat_div_pow_le_mul_pow_of_nat 37157 250000 25 66 125 1 13 50 1 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 18, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) ((429 : Rat) / (3125 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 66 125 18 1 1 10 429 3125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 19, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 19, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) ((429 : Rat) / (3125 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 38 539 2000 10 66 125 19 1 1 10 429 3125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 18, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 66 125 18 472241 500000 10 37157 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 19, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 19, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 38 539 2000 10 66 125 19 472241 500000 10 37157 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_3 ((1199 : Rat) / (5000 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((37157 : Rat) / (250000 : Rat)) ((32183 : Rat) / (200000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_3]; grind only)
        (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_3]; grind only)
        (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
        (rat_div_pos_of_nat 37157 250000 (by decide) (by decide))
        (rat_div_pos_of_nat 32183 200000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          exact rat_div_pow_le_mul_pow_of_nat 37157 250000 25 66 125 1 13 50 1 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          exact rat_div_pow_le_mul_pow_of_nat 32183 200000 25 66 125 1 13 50 1 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 18, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 2 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 66 125 18 472241 500000 10 37157 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 2 19, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 19, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 2 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 38 539 2000 10 66 125 19 472241 500000 10 37157 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 2 18, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 18, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 2) ((32183 : Rat) / (200000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 2 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 10 66 125 18 892047 1000000 10 32183 200000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_3]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 2 19, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 19, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 2) ((32183 : Rat) / (200000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 2 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 38 539 2000 10 66 125 19 892047 1000000 10 32183 200000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_4 ((1199 : Rat) / (5000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((842523 : Rat) / (1000000 : Rat)) ((9 : Rat) / (100000 : Rat)) ((67 : Rat) / (500000 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_4]; grind only)
          (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_4]; grind only)
          (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 842523 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 9 100000 (by decide) (by decide))
          (rat_div_pos_of_nat 67 500000 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1723683599 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 842523 1000000 25 1723683599 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            exact rat_div_pow_le_mul_pow_of_nat 9 100000 25 66 125 4 11 50 5 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            exact rat_div_pow_le_mul_pow_of_nat 67 500000 25 66 125 4 11 50 5 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 9 18, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 18, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 9) ((9 : Rat) / (100000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 162 539 2000 45 66 125 72 892047 1000000 45 9 100000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 19, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 9) ((9 : Rat) / (100000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 66 125 76 892047 1000000 45 9 100000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 9 18, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 18, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 9) ((67 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 162 539 2000 45 66 125 72 842523 1000000 45 67 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 19, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 9) ((67 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 66 125 76 842523 1000000 45 67 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((842523 : Rat) / (1000000 : Rat)) ((792981 : Rat) / (1000000 : Rat)) ((373 : Rat) / (62500 : Rat)) ((1883 : Rat) / (250000 : Rat))
            (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
            (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
            (by dsimp only [sec8_dense_cert_5]; grind only)
            (rat_div_pos_of_nat 842523 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 792981 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 373 62500 (by decide) (by decide))
            (rat_div_pos_of_nat 1883 250000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1723683599 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 842523 1000000 25 1723683599 125000000000 (by decide) (by decide) (by decide))
            (by
              have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1894328275301 : Rat) / (625000000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 792981 1000000 25 1894328275301 625000000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              exact rat_div_pow_le_mul_pow_of_nat 373 62500 25 66 125 2 11 50 3 22 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              exact rat_div_pow_le_mul_pow_of_nat 1883 250000 25 66 125 2 11 50 3 21 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 18, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 18, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 90 539 2000 25 5129 10000 36 842523 1000000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 19, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 5129 10000 38 842523 1000000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 18, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 18, rat_mul_pow (((792981 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((792981 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 90 539 2000 25 5129 10000 36 792981 1000000 25 1883 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 19, rat_mul_pow (((792981 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((792981 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 5129 10000 38 792981 1000000 25 1883 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((792981 : Rat) / (1000000 : Rat)) ((46647 : Rat) / (62500 : Rat)) ((1883 : Rat) / (250000 : Rat)) ((4753 : Rat) / (500000 : Rat))
              (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
              (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
              (by dsimp only [sec8_dense_cert_5]; grind only)
              (rat_div_pos_of_nat 792981 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 46647 62500 (by decide) (by decide))
              (rat_div_pos_of_nat 1883 250000 (by decide) (by decide))
              (rat_div_pos_of_nat 4753 500000 (by decide) (by decide))
              (by
                have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1894328275301 : Rat) / (625000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 792981 1000000 25 1894328275301 625000000000000 (by decide) (by decide) (by decide))
              (by
                have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((2081866774555799 : Rat) / (3125000000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 46647 62500 25 2081866774555799 3125000000000000000 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                exact rat_div_pow_le_mul_pow_of_nat 1883 250000 25 66 125 2 11 50 3 21 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                exact rat_div_pow_le_mul_pow_of_nat 4753 500000 25 66 125 2 11 50 3 20 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 18, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 18, rat_mul_pow (((792981 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((792981 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 90 539 2000 25 5129 10000 36 792981 1000000 25 1883 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 19, rat_mul_pow (((792981 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((792981 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 5129 10000 38 792981 1000000 25 1883 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 18, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 18, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 5) ((4753 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 5 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 90 539 2000 25 5129 10000 36 46647 62500 25 4753 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 19, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 5) ((4753 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 5 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 5129 10000 38 46647 62500 25 4753 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (ConeSchedule.step sec8_dense_cert_6 ((999 : Rat) / (5000 : Rat)) ((46647 : Rat) / (62500 : Rat)) ((69979 : Rat) / (100000 : Rat)) ((37 : Rat) / (62500 : Rat)) ((429 : Rat) / (500000 : Rat))
                (by decide) (by dsimp only [sec8_dense_cert_6]; grind only)
                (rat_div_pos_of_nat 999 5000 (by decide) (by decide))
                (by dsimp only [sec8_dense_cert_6]; grind only)
                (rat_div_pos_of_nat 46647 62500 (by decide) (by decide))
                (rat_div_pos_of_nat 69979 100000 (by decide) (by decide))
                (rat_div_pos_of_nat 37 62500 (by decide) (by decide))
                (rat_div_pos_of_nat 429 500000 (by decide) (by decide))
                (by
                  have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((2081866774555799 : Rat) / (3125000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 46647 62500 25 2081866774555799 3125000000000000000 (by decide) (by decide) (by decide))
                (by
                  have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2079784907781243201 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 69979 100000 25 2079784907781243201 15625000000000000000000 (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  exact rat_div_pow_le_mul_pow_of_nat 37 62500 25 66 125 4 13 50 5 20 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  exact rat_div_pow_le_mul_pow_of_nat 429 500000 25 66 125 4 13 50 5 19 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 9 18, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((5221 : Rat) / (10000 : Rat)) 4 18, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 9) ((37 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 9 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 162 539 2000 45 5221 10000 72 46647 62500 45 37 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((5221 : Rat) / (10000 : Rat)) 4 19, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 9) ((37 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 9 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 5221 10000 76 46647 62500 45 37 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 9 18, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((5221 : Rat) / (10000 : Rat)) 4 18, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 9) ((429 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((69979 : Rat) / (100000 : Rat)) 9 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 162 539 2000 45 5221 10000 72 69979 100000 45 429 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((5221 : Rat) / (10000 : Rat)) 4 19, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 9) ((429 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((69979 : Rat) / (100000 : Rat)) 9 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 5221 10000 76 69979 100000 45 429 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (ConeSchedule.finish sec8_end_cert_9 ((69979 : Rat) / (100000 : Rat)) ((8489 : Rat) / (31250 : Rat))
                  (by decide) (by rfl) (by dsimp only [sec8_end_cert_9]; grind only)
                  (rat_div_pos_of_nat 69979 100000 (by decide) (by decide))
                  (rat_div_pos_of_nat 8489 31250 (by decide) (by decide))
                  (by
                    have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2079784907781243201 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 69979 100000 25 2079784907781243201 15625000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_end_cert_9]
                    exact rat_div_pow_le_of_nat 8489 31250 25 9 50 19 (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_end_cert_9]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 18, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((1037 : Rat) / (2000 : Rat)) 2 18, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 3 * ((8489 : Rat) / (31250 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 2) 5, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 3) (((8489 : Rat) / (31250 : Rat)) ^ 3) 5, ← rat_pow_mul ((69979 : Rat) / (100000 : Rat)) 3 5, ← rat_pow_mul ((8489 : Rat) / (31250 : Rat)) 3 5, ← rat_pow_mul ((66 : Rat) / 125) 2 5, rat_mul_four_assoc]
                    exact rat_two_pow_le_four_pow_of_nat 781 1000 90 539 2000 25 1037 2000 36 69979 100000 15 8489 31250 15 66 125 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_end_cert_9]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((1037 : Rat) / (2000 : Rat)) 2 19, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 3 * ((8489 : Rat) / (31250 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 2) 5, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 3) (((8489 : Rat) / (31250 : Rat)) ^ 3) 5, ← rat_pow_mul ((69979 : Rat) / (100000 : Rat)) 3 5, ← rat_pow_mul ((8489 : Rat) / (31250 : Rat)) 3 5, ← rat_pow_mul ((66 : Rat) / 125) 2 5, rat_mul_four_assoc]
                    exact rat_two_pow_le_four_pow_of_nat 781 1000 95 539 2000 25 1037 2000 38 69979 100000 15 8489 31250 15 66 125 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_11 : MidConeRunProp 19 5 4 1 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_3 ((1199 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((429 : Rat) / (3125 : Rat)) ((37157 : Rat) / (250000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_3]; grind only)
      (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_3]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
      (rat_div_pos_of_nat 429 3125 (by decide) (by decide))
      (rat_div_pos_of_nat 37157 250000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        exact rat_div_pow_le_mul_pow_of_nat 429 3125 25 66 125 1 13 50 1 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        exact rat_div_pow_le_mul_pow_of_nat 37157 250000 25 66 125 1 13 50 1 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 19, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 19, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) ((429 : Rat) / (3125 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 38 539 2000 10 66 125 19 1 1 10 429 3125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 4, ← rat_pow_mul ((539 : Rat) / 2000) 2 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 4, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 2) ((429 : Rat) / (3125 : Rat)) 1, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 2 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 8 539 2000 2 66 125 4 1 1 2 429 3125 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 19, ← rat_pow_mul ((539 : Rat) / 2000) 2 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 19, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 2 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 38 539 2000 10 66 125 19 472241 500000 10 37157 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_3]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 2 4, ← rat_pow_mul ((539 : Rat) / 2000) 2 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 4, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 2) ((37157 : Rat) / (250000 : Rat)) 1, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 2 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 8 539 2000 2 66 125 4 472241 500000 2 37157 250000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_4 ((1199 : Rat) / (5000 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((3 : Rat) / (50000 : Rat)) ((9 : Rat) / (100000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_4]; grind only)
        (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_4]; grind only)
        (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
        (rat_div_pos_of_nat 3 50000 (by decide) (by decide))
        (rat_div_pos_of_nat 9 100000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          exact rat_div_pow_le_mul_pow_of_nat 3 50000 25 66 125 4 11 50 5 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          exact rat_div_pow_le_mul_pow_of_nat 9 100000 25 66 125 4 11 50 5 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 19, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 9) ((3 : Rat) / (50000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 9 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 66 125 76 472241 500000 45 3 50000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 4, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 9) ((3 : Rat) / (50000 : Rat)) 1, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 9 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 66 125 16 472241 500000 9 3 50000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 19, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 9) ((9 : Rat) / (100000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 66 125 76 892047 1000000 45 9 100000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 4, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 9) ((9 : Rat) / (100000 : Rat)) 1, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 9 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 66 125 16 892047 1000000 9 9 100000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_4 ((1199 : Rat) / (5000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((842523 : Rat) / (1000000 : Rat)) ((9 : Rat) / (100000 : Rat)) ((67 : Rat) / (500000 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_4]; grind only)
          (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_4]; grind only)
          (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 842523 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 9 100000 (by decide) (by decide))
          (rat_div_pos_of_nat 67 500000 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1723683599 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 842523 1000000 25 1723683599 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            exact rat_div_pow_le_mul_pow_of_nat 9 100000 25 66 125 4 11 50 5 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            exact rat_div_pow_le_mul_pow_of_nat 67 500000 25 66 125 4 11 50 5 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 19, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 9) ((9 : Rat) / (100000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 66 125 76 892047 1000000 45 9 100000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 4, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 9) ((9 : Rat) / (100000 : Rat)) 1, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 9 1, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 66 125 16 892047 1000000 9 9 100000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 19, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 9) ((67 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 66 125 76 842523 1000000 45 67 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_4]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 4, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 9) ((67 : Rat) / (500000 : Rat)) 1, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 9 1, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 66 125 16 842523 1000000 9 67 500000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((842523 : Rat) / (1000000 : Rat)) ((792981 : Rat) / (1000000 : Rat)) ((373 : Rat) / (62500 : Rat)) ((1883 : Rat) / (250000 : Rat))
            (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
            (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
            (by dsimp only [sec8_dense_cert_5]; grind only)
            (rat_div_pos_of_nat 842523 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 792981 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 373 62500 (by decide) (by decide))
            (rat_div_pos_of_nat 1883 250000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1723683599 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 842523 1000000 25 1723683599 125000000000 (by decide) (by decide) (by decide))
            (by
              have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1894328275301 : Rat) / (625000000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 792981 1000000 25 1894328275301 625000000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              exact rat_div_pow_le_mul_pow_of_nat 373 62500 25 66 125 2 11 50 3 22 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              exact rat_div_pow_le_mul_pow_of_nat 1883 250000 25 66 125 2 11 50 3 21 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 19, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 5129 10000 38 842523 1000000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 1, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 842523 1000000 5 373 62500 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 19, rat_mul_pow (((792981 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((792981 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 5129 10000 38 792981 1000000 25 1883 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((792981 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 1, ← rat_pow_mul ((792981 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 792981 1000000 5 1883 250000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((792981 : Rat) / (1000000 : Rat)) ((46647 : Rat) / (62500 : Rat)) ((1883 : Rat) / (250000 : Rat)) ((4753 : Rat) / (500000 : Rat))
              (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
              (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
              (by dsimp only [sec8_dense_cert_5]; grind only)
              (rat_div_pos_of_nat 792981 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 46647 62500 (by decide) (by decide))
              (rat_div_pos_of_nat 1883 250000 (by decide) (by decide))
              (rat_div_pos_of_nat 4753 500000 (by decide) (by decide))
              (by
                have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1894328275301 : Rat) / (625000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 792981 1000000 25 1894328275301 625000000000000 (by decide) (by decide) (by decide))
              (by
                have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((2081866774555799 : Rat) / (3125000000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 46647 62500 25 2081866774555799 3125000000000000000 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                exact rat_div_pow_le_mul_pow_of_nat 1883 250000 25 66 125 2 11 50 3 21 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                exact rat_div_pow_le_mul_pow_of_nat 4753 500000 25 66 125 2 11 50 3 20 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 19, rat_mul_pow (((792981 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((792981 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 5129 10000 38 792981 1000000 25 1883 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((792981 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 1, ← rat_pow_mul ((792981 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 792981 1000000 5 1883 250000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 19, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 5) ((4753 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 5 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 5129 10000 38 46647 62500 25 4753 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 5) ((4753 : Rat) / (500000 : Rat)) 1, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 5 1, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 46647 62500 5 4753 500000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (ConeSchedule.step sec8_dense_cert_6 ((999 : Rat) / (5000 : Rat)) ((46647 : Rat) / (62500 : Rat)) ((69979 : Rat) / (100000 : Rat)) ((37 : Rat) / (62500 : Rat)) ((429 : Rat) / (500000 : Rat))
                (by decide) (by dsimp only [sec8_dense_cert_6]; grind only)
                (rat_div_pos_of_nat 999 5000 (by decide) (by decide))
                (by dsimp only [sec8_dense_cert_6]; grind only)
                (rat_div_pos_of_nat 46647 62500 (by decide) (by decide))
                (rat_div_pos_of_nat 69979 100000 (by decide) (by decide))
                (rat_div_pos_of_nat 37 62500 (by decide) (by decide))
                (rat_div_pos_of_nat 429 500000 (by decide) (by decide))
                (by
                  have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((2081866774555799 : Rat) / (3125000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 46647 62500 25 2081866774555799 3125000000000000000 (by decide) (by decide) (by decide))
                (by
                  have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2079784907781243201 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 69979 100000 25 2079784907781243201 15625000000000000000000 (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  exact rat_div_pow_le_mul_pow_of_nat 37 62500 25 66 125 4 13 50 5 20 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  exact rat_div_pow_le_mul_pow_of_nat 429 500000 25 66 125 4 13 50 5 19 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((5221 : Rat) / (10000 : Rat)) 4 19, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 9) ((37 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 9 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 5221 10000 76 46647 62500 45 37 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((5221 : Rat) / (10000 : Rat)) 4 4, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 9) ((37 : Rat) / (62500 : Rat)) 1, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 9 1, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 5221 10000 16 46647 62500 9 37 62500 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 9 19, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((5221 : Rat) / (10000 : Rat)) 4 19, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 9) ((429 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((69979 : Rat) / (100000 : Rat)) 9 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 171 539 2000 45 5221 10000 76 69979 100000 45 429 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_6]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((5221 : Rat) / (10000 : Rat)) 4 4, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 9) ((429 : Rat) / (500000 : Rat)) 1, ← rat_pow_mul ((69979 : Rat) / (100000 : Rat)) 9 1, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 5221 10000 16 69979 100000 9 429 500000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (ConeSchedule.step sec8_dense_cert_7 ((999 : Rat) / (5000 : Rat)) ((69979 : Rat) / (100000 : Rat)) ((164033 : Rat) / (250000 : Rat)) ((5999 : Rat) / (500000 : Rat)) ((15143 : Rat) / (1000000 : Rat))
                  (by decide) (by dsimp only [sec8_dense_cert_7]; grind only)
                  (rat_div_pos_of_nat 999 5000 (by decide) (by decide))
                  (by dsimp only [sec8_dense_cert_7]; grind only)
                  (rat_div_pos_of_nat 69979 100000 (by decide) (by decide))
                  (rat_div_pos_of_nat 164033 250000 (by decide) (by decide))
                  (rat_div_pos_of_nat 5999 500000 (by decide) (by decide))
                  (rat_div_pos_of_nat 15143 1000000 (by decide) (by decide))
                  (by
                    have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2079784907781243201 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 69979 100000 25 2079784907781243201 15625000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    have hqp : (((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2077705122873461957799 : Rat) / (78125000000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 164033 250000 25 2077705122873461957799 78125000000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    exact rat_div_pow_le_mul_pow_of_nat 5999 500000 25 66 125 2 11 50 3 19 (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    exact rat_div_pow_le_mul_pow_of_nat 15143 1000000 25 66 125 2 11 50 3 18 (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 19, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 5) ((5999 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((69979 : Rat) / (100000 : Rat)) 5 5, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 66 125 38 69979 100000 25 5999 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 4, rat_mul_pow (((69979 : Rat) / (100000 : Rat)) ^ 5) ((5999 : Rat) / (500000 : Rat)) 1, ← rat_pow_mul ((69979 : Rat) / (100000 : Rat)) 5 1, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 66 125 8 69979 100000 5 5999 500000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 19, rat_mul_pow (((164033 : Rat) / (250000 : Rat)) ^ 5) ((15143 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((164033 : Rat) / (250000 : Rat)) 5 5, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 66 125 38 164033 250000 25 15143 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 4, rat_mul_pow (((164033 : Rat) / (250000 : Rat)) ^ 5) ((15143 : Rat) / (1000000 : Rat)) 1, ← rat_pow_mul ((164033 : Rat) / (250000 : Rat)) 5 1, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 66 125 8 164033 250000 5 15143 1000000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (ConeSchedule.step sec8_dense_cert_7 ((999 : Rat) / (5000 : Rat)) ((164033 : Rat) / (250000 : Rat)) ((307599 : Rat) / (500000 : Rat)) ((15143 : Rat) / (1000000 : Rat)) ((2389 : Rat) / (125000 : Rat))
                    (by decide) (by dsimp only [sec8_dense_cert_7]; grind only)
                    (rat_div_pos_of_nat 999 5000 (by decide) (by decide))
                    (by dsimp only [sec8_dense_cert_7]; grind only)
                    (rat_div_pos_of_nat 164033 250000 (by decide) (by decide))
                    (rat_div_pos_of_nat 307599 500000 (by decide) (by decide))
                    (rat_div_pos_of_nat 15143 1000000 (by decide) (by decide))
                    (rat_div_pos_of_nat 2389 125000 (by decide) (by decide))
                    (by
                      have hqp : (((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2077705122873461957799 : Rat) / (78125000000000000000000000 : Rat)) := by grind only
                      rw [hqp]
                      exact rat_div_pow_le_rat_of_nat 164033 250000 25 2077705122873461957799 78125000000000000000000000 (by decide) (by decide) (by decide))
                    (by
                      have hqp : ((((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2075627417750588495841201 : Rat) / (390625000000000000000000000000 : Rat)) := by grind only
                      rw [hqp]
                      exact rat_div_pow_le_rat_of_nat 307599 500000 25 2075627417750588495841201 390625000000000000000000000000 (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_7]
                      exact rat_div_pow_le_mul_pow_of_nat 15143 1000000 25 66 125 2 11 50 3 18 (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_7]
                      exact rat_div_pow_le_mul_pow_of_nat 2389 125000 25 66 125 2 11 50 3 17 (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_7]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 19, rat_mul_pow (((164033 : Rat) / (250000 : Rat)) ^ 5) ((15143 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((164033 : Rat) / (250000 : Rat)) 5 5, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 66 125 38 164033 250000 25 15143 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_7]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 4, rat_mul_pow (((164033 : Rat) / (250000 : Rat)) ^ 5) ((15143 : Rat) / (1000000 : Rat)) 1, ← rat_pow_mul ((164033 : Rat) / (250000 : Rat)) 5 1, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 66 125 8 164033 250000 5 15143 1000000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_7]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 19, rat_mul_pow (((307599 : Rat) / (500000 : Rat)) ^ 5) ((2389 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((307599 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 95 539 2000 25 66 125 38 307599 500000 25 2389 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_7]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 4, rat_mul_pow (((307599 : Rat) / (500000 : Rat)) ^ 5) ((2389 : Rat) / (125000 : Rat)) 1, ← rat_pow_mul ((307599 : Rat) / (500000 : Rat)) 5 1, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 66 125 8 307599 500000 5 2389 125000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (ConeSchedule.finish sec8_end_cert_9 ((307599 : Rat) / (500000 : Rat)) ((311591 : Rat) / (1000000 : Rat))
                      (by decide) (by rfl) (by dsimp only [sec8_end_cert_9]; grind only)
                      (rat_div_pos_of_nat 307599 500000 (by decide) (by decide))
                      (rat_div_pos_of_nat 311591 1000000 (by decide) (by decide))
                      (by
                        have hqp : ((((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2075627417750588495841201 : Rat) / (390625000000000000000000000000 : Rat)) := by grind only
                        rw [hqp]
                        exact rat_div_pow_le_rat_of_nat 307599 500000 25 2075627417750588495841201 390625000000000000000000000000 (by decide) (by decide) (by decide))
                      (by
                        dsimp only [sec8_end_cert_9]
                        exact rat_div_pow_le_of_nat 311591 1000000 25 9 50 17 (by decide) (by decide) (by decide))
                      (by
                        dsimp only [sec8_end_cert_9]
                        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 19, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((1037 : Rat) / (2000 : Rat)) 2 19, rat_mul_pow (((307599 : Rat) / (500000 : Rat)) ^ 3 * ((311591 : Rat) / (1000000 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 2) 5, rat_mul_pow (((307599 : Rat) / (500000 : Rat)) ^ 3) (((311591 : Rat) / (1000000 : Rat)) ^ 3) 5, ← rat_pow_mul ((307599 : Rat) / (500000 : Rat)) 3 5, ← rat_pow_mul ((311591 : Rat) / (1000000 : Rat)) 3 5, ← rat_pow_mul ((66 : Rat) / 125) 2 5, rat_mul_four_assoc]
                        exact rat_two_pow_le_four_pow_of_nat 781 1000 95 539 2000 25 1037 2000 38 307599 500000 15 311591 1000000 15 66 125 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                      (by
                        dsimp only [sec8_end_cert_9]
                        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((1037 : Rat) / (2000 : Rat)) 2 4, rat_mul_pow (((307599 : Rat) / (500000 : Rat)) ^ 3 * ((311591 : Rat) / (1000000 : Rat)) ^ 3) (((66 : Rat) / 125) ^ 2) 1, rat_mul_pow (((307599 : Rat) / (500000 : Rat)) ^ 3) (((311591 : Rat) / (1000000 : Rat)) ^ 3) 1, ← rat_pow_mul ((307599 : Rat) / (500000 : Rat)) 3 1, ← rat_pow_mul ((311591 : Rat) / (1000000 : Rat)) 3 1, ← rat_pow_mul ((66 : Rat) / 125) 2 1, rat_mul_four_assoc]
                        exact rat_two_pow_le_four_pow_of_nat 781 1000 20 539 2000 5 1037 2000 8 307599 500000 3 311591 1000000 3 66 125 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_12 : MidConeRunProp 4 1 21 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_4 ((1199 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((190993762971 : Rat) / (4768371582031250 : Rat)) ((3 : Rat) / (50000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_4]; grind only)
      (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_4]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
      (rat_div_pos_of_nat 190993762971 4768371582031250 (by decide) (by decide))
      (rat_div_pos_of_nat 3 50000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        exact rat_div_pow_le_mul_pow_of_nat 190993762971 4768371582031250 25 66 125 4 11 50 5 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        exact rat_div_pow_le_mul_pow_of_nat 3 50000 25 66 125 4 11 50 5 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 4, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 9) ((190993762971 : Rat) / (4768371582031250 : Rat)) 1, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 9 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 66 125 16 1 1 9 190993762971 4768371582031250 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 21, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 21, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 9) ((190993762971 : Rat) / (4768371582031250 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 9 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 189 539 2000 45 66 125 84 1 1 45 190993762971 4768371582031250 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 4, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 9) ((3 : Rat) / (50000 : Rat)) 1, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 9 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 66 125 16 472241 500000 9 3 50000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 21, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 21, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 9) ((3 : Rat) / (50000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 9 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 189 539 2000 45 66 125 84 472241 500000 45 3 50000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_4 ((1199 : Rat) / (5000 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((3 : Rat) / (50000 : Rat)) ((9 : Rat) / (100000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_4]; grind only)
        (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_4]; grind only)
        (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
        (rat_div_pos_of_nat 3 50000 (by decide) (by decide))
        (rat_div_pos_of_nat 9 100000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          exact rat_div_pow_le_mul_pow_of_nat 3 50000 25 66 125 4 11 50 5 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          exact rat_div_pow_le_mul_pow_of_nat 9 100000 25 66 125 4 11 50 5 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 4, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 9) ((3 : Rat) / (50000 : Rat)) 1, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 9 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 66 125 16 472241 500000 9 3 50000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 9 21, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 21, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 9) ((3 : Rat) / (50000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 9 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 189 539 2000 45 66 125 84 472241 500000 45 3 50000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 9 4, ← rat_pow_mul ((539 : Rat) / 2000) 9 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 4, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 9) ((9 : Rat) / (100000 : Rat)) 1, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 9 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 36 539 2000 9 66 125 16 892047 1000000 9 9 100000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_4]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 9 21, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 21, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 9) ((9 : Rat) / (100000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 9 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 189 539 2000 45 66 125 84 892047 1000000 45 9 100000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((839593 : Rat) / (1000000 : Rat)) ((591 : Rat) / (125000 : Rat)) ((373 : Rat) / (62500 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
          (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_5]; grind only)
          (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 839593 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 591 125000 (by decide) (by decide))
          (rat_div_pos_of_nat 373 62500 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1579923499 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 839593 1000000 25 1579923499 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            exact rat_div_pow_le_mul_pow_of_nat 591 125000 25 66 125 2 11 50 3 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            exact rat_div_pow_le_mul_pow_of_nat 373 62500 25 66 125 2 11 50 3 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 1, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 892047 1000000 5 591 125000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 892047 1000000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((839593 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 1, ← rat_pow_mul ((839593 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 839593 1000000 5 373 62500 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((839593 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((839593 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 839593 1000000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((839593 : Rat) / (1000000 : Rat)) ((790223 : Rat) / (1000000 : Rat)) ((373 : Rat) / (62500 : Rat)) ((1883 : Rat) / (250000 : Rat))
            (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
            (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
            (by dsimp only [sec8_dense_cert_5]; grind only)
            (rat_div_pos_of_nat 839593 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 790223 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 373 62500 (by decide) (by decide))
            (rat_div_pos_of_nat 1883 250000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1579923499 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 839593 1000000 25 1579923499 125000000000 (by decide) (by decide) (by decide))
            (by
              have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1736335925401 : Rat) / (625000000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 790223 1000000 25 1736335925401 625000000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              exact rat_div_pow_le_mul_pow_of_nat 373 62500 25 66 125 2 11 50 3 22 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              exact rat_div_pow_le_mul_pow_of_nat 1883 250000 25 66 125 2 11 50 3 21 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((839593 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 1, ← rat_pow_mul ((839593 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 839593 1000000 5 373 62500 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((839593 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((839593 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 839593 1000000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((790223 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 1, ← rat_pow_mul ((790223 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 790223 1000000 5 1883 250000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((790223 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((790223 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 790223 1000000 25 1883 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((790223 : Rat) / (1000000 : Rat)) ((743757 : Rat) / (1000000 : Rat)) ((1883 : Rat) / (250000 : Rat)) ((4753 : Rat) / (500000 : Rat))
              (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
              (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
              (by dsimp only [sec8_dense_cert_5]; grind only)
              (rat_div_pos_of_nat 790223 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 743757 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 1883 250000 (by decide) (by decide))
              (rat_div_pos_of_nat 4753 500000 (by decide) (by decide))
              (by
                have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1736335925401 : Rat) / (625000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 790223 1000000 25 1736335925401 625000000000000 (by decide) (by decide) (by decide))
              (by
                have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1908233182015699 : Rat) / (3125000000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 743757 1000000 25 1908233182015699 3125000000000000000 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                exact rat_div_pow_le_mul_pow_of_nat 1883 250000 25 66 125 2 11 50 3 21 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                exact rat_div_pow_le_mul_pow_of_nat 4753 500000 25 66 125 2 11 50 3 20 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((790223 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 1, ← rat_pow_mul ((790223 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 790223 1000000 5 1883 250000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((790223 : Rat) / (1000000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((790223 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 790223 1000000 25 1883 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 4, rat_mul_pow (((743757 : Rat) / (1000000 : Rat)) ^ 5) ((4753 : Rat) / (500000 : Rat)) 1, ← rat_pow_mul ((743757 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 5129 10000 8 743757 1000000 5 4753 500000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_5]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((743757 : Rat) / (1000000 : Rat)) ^ 5) ((4753 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((743757 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 743757 1000000 25 4753 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((743757 : Rat) / (1000000 : Rat)) ((700023 : Rat) / (1000000 : Rat)) ((9649 : Rat) / (250000 : Rat)) ((5677 : Rat) / (125000 : Rat))
                (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
                (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
                (by dsimp only [sec8_dense_cert_10]; grind only)
                (rat_div_pos_of_nat 743757 1000000 (by decide) (by decide))
                (rat_div_pos_of_nat 700023 1000000 (by decide) (by decide))
                (rat_div_pos_of_nat 9649 250000 (by decide) (by decide))
                (rat_div_pos_of_nat 5677 125000 (by decide) (by decide))
                (by
                  have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1908233182015699 : Rat) / (3125000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 743757 1000000 25 1908233182015699 3125000000000000000 (by decide) (by decide) (by decide))
                (by
                  have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((2097148267035253201 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 700023 1000000 25 2097148267035253201 15625000000000000000000 (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  exact rat_div_pow_le_mul_pow_of_nat 9649 250000 25 66 125 1 9 50 2 20 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  exact rat_div_pow_le_mul_pow_of_nat 5677 125000 25 66 125 1 9 50 2 19 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 4, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 4, rat_mul_pow (((743757 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 1, ← rat_pow_mul ((743757 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 12 539 2000 3 1261 2500 4 743757 1000000 3 9649 250000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 21, rat_mul_pow (((743757 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((743757 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 1261 2500 21 743757 1000000 15 9649 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 4, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 4, rat_mul_pow (((700023 : Rat) / (1000000 : Rat)) ^ 3) ((5677 : Rat) / (125000 : Rat)) 1, ← rat_pow_mul ((700023 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 12 539 2000 3 1261 2500 4 700023 1000000 3 5677 125000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 21, rat_mul_pow (((700023 : Rat) / (1000000 : Rat)) ^ 3) ((5677 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((700023 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 1261 2500 21 700023 1000000 15 5677 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (ConeSchedule.step sec8_dense_cert_7 ((999 : Rat) / (5000 : Rat)) ((700023 : Rat) / (1000000 : Rat)) ((656351 : Rat) / (1000000 : Rat)) ((5999 : Rat) / (500000 : Rat)) ((15143 : Rat) / (1000000 : Rat))
                  (by decide) (by dsimp only [sec8_dense_cert_7]; grind only)
                  (rat_div_pos_of_nat 999 5000 (by decide) (by decide))
                  (by dsimp only [sec8_dense_cert_7]; grind only)
                  (rat_div_pos_of_nat 700023 1000000 (by decide) (by decide))
                  (rat_div_pos_of_nat 656351 1000000 (by decide) (by decide))
                  (rat_div_pos_of_nat 5999 500000 (by decide) (by decide))
                  (rat_div_pos_of_nat 15143 1000000 (by decide) (by decide))
                  (by
                    have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((2097148267035253201 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 700023 1000000 25 2097148267035253201 15625000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    have hqp : (((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2095051118768217947799 : Rat) / (78125000000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 656351 1000000 25 2095051118768217947799 78125000000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    exact rat_div_pow_le_mul_pow_of_nat 5999 500000 25 66 125 2 11 50 3 19 (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    exact rat_div_pow_le_mul_pow_of_nat 15143 1000000 25 66 125 2 11 50 3 18 (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 4, rat_mul_pow (((700023 : Rat) / (1000000 : Rat)) ^ 5) ((5999 : Rat) / (500000 : Rat)) 1, ← rat_pow_mul ((700023 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 66 125 8 700023 1000000 5 5999 500000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 21, rat_mul_pow (((700023 : Rat) / (1000000 : Rat)) ^ 5) ((5999 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((700023 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 66 125 42 700023 1000000 25 5999 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 4, ← rat_pow_mul ((539 : Rat) / 2000) 5 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 4, rat_mul_pow (((656351 : Rat) / (1000000 : Rat)) ^ 5) ((15143 : Rat) / (1000000 : Rat)) 1, ← rat_pow_mul ((656351 : Rat) / (1000000 : Rat)) 5 1, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 20 539 2000 5 66 125 8 656351 1000000 5 15143 1000000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 21, rat_mul_pow (((656351 : Rat) / (1000000 : Rat)) ^ 5) ((15143 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((656351 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 66 125 42 656351 1000000 25 15143 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (ConeSchedule.step sec8_dense_cert_9 ((999 : Rat) / (5000 : Rat)) ((656351 : Rat) / (1000000 : Rat)) ((615403 : Rat) / (1000000 : Rat)) ((26721 : Rat) / (500000 : Rat)) ((62887 : Rat) / (1000000 : Rat))
                    (by decide) (by dsimp only [sec8_dense_cert_9]; grind only)
                    (rat_div_pos_of_nat 999 5000 (by decide) (by decide))
                    (by dsimp only [sec8_dense_cert_9]; grind only)
                    (rat_div_pos_of_nat 656351 1000000 (by decide) (by decide))
                    (rat_div_pos_of_nat 615403 1000000 (by decide) (by decide))
                    (rat_div_pos_of_nat 26721 500000 (by decide) (by decide))
                    (rat_div_pos_of_nat 62887 1000000 (by decide) (by decide))
                    (by
                      have hqp : (((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2095051118768217947799 : Rat) / (78125000000000000000000000 : Rat)) := by grind only
                      rw [hqp]
                      exact rat_div_pow_le_rat_of_nat 656351 1000000 25 2095051118768217947799 78125000000000000000000000 (by decide) (by decide) (by decide))
                    (by
                      have hqp : ((((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2092956067649449729851201 : Rat) / (390625000000000000000000000000 : Rat)) := by grind only
                      rw [hqp]
                      exact rat_div_pow_le_rat_of_nat 615403 1000000 25 2092956067649449729851201 390625000000000000000000000000 (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      exact rat_div_pow_le_mul_pow_of_nat 26721 500000 25 66 125 1 9 50 2 18 (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      exact rat_div_pow_le_mul_pow_of_nat 62887 1000000 25 66 125 1 9 50 2 17 (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 4, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((519 : Rat) / (1000 : Rat)) 1 4, rat_mul_pow (((656351 : Rat) / (1000000 : Rat)) ^ 3) ((26721 : Rat) / (500000 : Rat)) 1, ← rat_pow_mul ((656351 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 12 539 2000 3 519 1000 4 656351 1000000 3 26721 500000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((519 : Rat) / (1000 : Rat)) 1 21, rat_mul_pow (((656351 : Rat) / (1000000 : Rat)) ^ 3) ((26721 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((656351 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 519 1000 21 656351 1000000 15 26721 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 4, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((519 : Rat) / (1000 : Rat)) 1 4, rat_mul_pow (((615403 : Rat) / (1000000 : Rat)) ^ 3) ((62887 : Rat) / (1000000 : Rat)) 1, ← rat_pow_mul ((615403 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 12 539 2000 3 519 1000 4 615403 1000000 3 62887 1000000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((519 : Rat) / (1000 : Rat)) 1 21, rat_mul_pow (((615403 : Rat) / (1000000 : Rat)) ^ 3) ((62887 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((615403 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 519 1000 21 615403 1000000 15 62887 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (ConeSchedule.finish sec8_end_cert_10 ((615403 : Rat) / (1000000 : Rat)) ((262643 : Rat) / (1000000 : Rat))
                      (by decide) (by rfl) (by dsimp only [sec8_end_cert_10]; grind only)
                      (rat_div_pos_of_nat 615403 1000000 (by decide) (by decide))
                      (rat_div_pos_of_nat 262643 1000000 (by decide) (by decide))
                      (by
                        have hqp : ((((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((2092956067649449729851201 : Rat) / (390625000000000000000000000000 : Rat)) := by grind only
                        rw [hqp]
                        exact rat_div_pow_le_rat_of_nat 615403 1000000 25 2092956067649449729851201 390625000000000000000000000000 (by decide) (by decide) (by decide))
                      (by
                        dsimp only [sec8_end_cert_10]
                        exact rat_div_pow_le_of_nat 262643 1000000 25 7 50 17 (by decide) (by decide) (by decide))
                      (by
                        dsimp only [sec8_end_cert_10]
                        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 4, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 4, rat_mul_pow (((615403 : Rat) / (1000000 : Rat)) ^ 2 * ((262643 : Rat) / (1000000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 1, rat_mul_pow (((615403 : Rat) / (1000000 : Rat)) ^ 2) (((262643 : Rat) / (1000000 : Rat)) ^ 2) 1, ← rat_pow_mul ((615403 : Rat) / (1000000 : Rat)) 2 1, ← rat_pow_mul ((262643 : Rat) / (1000000 : Rat)) 2 1, ← rat_pow_mul ((66 : Rat) / 125) 1 1, rat_mul_four_assoc]
                        exact rat_two_pow_le_four_pow_of_nat 781 1000 12 539 2000 3 521 1000 4 615403 1000000 2 262643 1000000 2 66 125 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                      (by
                        dsimp only [sec8_end_cert_10]
                        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 21, rat_mul_pow (((615403 : Rat) / (1000000 : Rat)) ^ 2 * ((262643 : Rat) / (1000000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 5, rat_mul_pow (((615403 : Rat) / (1000000 : Rat)) ^ 2) (((262643 : Rat) / (1000000 : Rat)) ^ 2) 5, ← rat_pow_mul ((615403 : Rat) / (1000000 : Rat)) 2 5, ← rat_pow_mul ((262643 : Rat) / (1000000 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 1 5, rat_mul_four_assoc]
                        exact rat_two_pow_le_four_pow_of_nat 781 1000 63 539 2000 15 521 1000 21 615403 1000000 10 262643 1000000 10 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_13 : MidConeRunProp 21 5 9 2 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_4 ((1199 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((190993762971 : Rat) / (4768371582031250 : Rat)) ((3 : Rat) / (50000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_4]; grind only)
      (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_4]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
      (rat_div_pos_of_nat 190993762971 4768371582031250 (by decide) (by decide))
      (rat_div_pos_of_nat 3 50000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        exact rat_div_pow_le_mul_pow_of_nat 190993762971 4768371582031250 25 66 125 4 11 50 5 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        exact rat_div_pow_le_mul_pow_of_nat 3 50000 25 66 125 4 11 50 5 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 21, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 21, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 9) ((190993762971 : Rat) / (4768371582031250 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 9 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 189 539 2000 45 66 125 84 1 1 45 190993762971 4768371582031250 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 9, ← rat_pow_mul ((539 : Rat) / 2000) 9 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 9, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 9) ((190993762971 : Rat) / (4768371582031250 : Rat)) 2, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 9 2, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 81 539 2000 18 66 125 36 1 1 18 190993762971 4768371582031250 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 21, ← rat_pow_mul ((539 : Rat) / 2000) 9 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 21, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 9) ((3 : Rat) / (50000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 9 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 189 539 2000 45 66 125 84 472241 500000 45 3 50000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_4]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 9 9, ← rat_pow_mul ((539 : Rat) / 2000) 9 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 4 9, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 9) ((3 : Rat) / (50000 : Rat)) 2, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 9 2, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 81 539 2000 18 66 125 36 472241 500000 18 3 50000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((177789 : Rat) / (200000 : Rat)) ((1873 : Rat) / (500000 : Rat)) ((591 : Rat) / (125000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
        (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_5]; grind only)
        (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 177789 200000 (by decide) (by decide))
        (rat_div_pos_of_nat 1873 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 591 125000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1317701 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 177789 200000 25 1317701 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          exact rat_div_pow_le_mul_pow_of_nat 1873 500000 25 66 125 2 11 50 3 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          exact rat_div_pow_le_mul_pow_of_nat 591 125000 25 66 125 2 11 50 3 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 472241 500000 25 1873 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 2, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 5 2, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 472241 500000 10 1873 500000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((177789 : Rat) / (200000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((177789 : Rat) / (200000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 177789 200000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((177789 : Rat) / (200000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 2, ← rat_pow_mul ((177789 : Rat) / (200000 : Rat)) 5 2, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 177789 200000 10 591 125000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((177789 : Rat) / (200000 : Rat)) ((836673 : Rat) / (1000000 : Rat)) ((591 : Rat) / (125000 : Rat)) ((373 : Rat) / (62500 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
          (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_5]; grind only)
          (rat_div_pos_of_nat 177789 200000 (by decide) (by decide))
          (rat_div_pos_of_nat 836673 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 591 125000 (by decide) (by decide))
          (rat_div_pos_of_nat 373 62500 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1317701 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 177789 200000 25 1317701 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1448153399 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 836673 1000000 25 1448153399 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            exact rat_div_pow_le_mul_pow_of_nat 591 125000 25 66 125 2 11 50 3 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            exact rat_div_pow_le_mul_pow_of_nat 373 62500 25 66 125 2 11 50 3 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((177789 : Rat) / (200000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((177789 : Rat) / (200000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 177789 200000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((177789 : Rat) / (200000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 2, ← rat_pow_mul ((177789 : Rat) / (200000 : Rat)) 5 2, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 177789 200000 10 591 125000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((836673 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((836673 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 836673 1000000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((836673 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 2, ← rat_pow_mul ((836673 : Rat) / (1000000 : Rat)) 5 2, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 836673 1000000 10 373 62500 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((836673 : Rat) / (1000000 : Rat)) ((31499 : Rat) / (40000 : Rat)) ((373 : Rat) / (62500 : Rat)) ((1883 : Rat) / (250000 : Rat))
            (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
            (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
            (by dsimp only [sec8_dense_cert_5]; grind only)
            (rat_div_pos_of_nat 836673 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 31499 40000 (by decide) (by decide))
            (rat_div_pos_of_nat 373 62500 (by decide) (by decide))
            (rat_div_pos_of_nat 1883 250000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1448153399 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 836673 1000000 25 1448153399 125000000000 (by decide) (by decide) (by decide))
            (by
              have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1591520585501 : Rat) / (625000000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 31499 40000 25 1591520585501 625000000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              exact rat_div_pow_le_mul_pow_of_nat 373 62500 25 66 125 2 11 50 3 22 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              exact rat_div_pow_le_mul_pow_of_nat 1883 250000 25 66 125 2 11 50 3 21 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((836673 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((836673 : Rat) / (1000000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 836673 1000000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((836673 : Rat) / (1000000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 2, ← rat_pow_mul ((836673 : Rat) / (1000000 : Rat)) 5 2, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 836673 1000000 10 373 62500 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 21, rat_mul_pow (((31499 : Rat) / (40000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((31499 : Rat) / (40000 : Rat)) 5 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 5129 10000 42 31499 40000 25 1883 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_5]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((31499 : Rat) / (40000 : Rat)) ^ 5) ((1883 : Rat) / (250000 : Rat)) 2, ← rat_pow_mul ((31499 : Rat) / (40000 : Rat)) 5 2, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 31499 40000 10 1883 250000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((31499 : Rat) / (40000 : Rat)) ((74117 : Rat) / (100000 : Rat)) ((32799 : Rat) / (1000000 : Rat)) ((9649 : Rat) / (250000 : Rat))
              (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
              (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
              (by dsimp only [sec8_dense_cert_10]; grind only)
              (rat_div_pos_of_nat 31499 40000 (by decide) (by decide))
              (rat_div_pos_of_nat 74117 100000 (by decide) (by decide))
              (rat_div_pos_of_nat 32799 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 9649 250000 (by decide) (by decide))
              (by
                have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1591520585501 : Rat) / (625000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 31499 40000 25 1591520585501 625000000000000 (by decide) (by decide) (by decide))
              (by
                have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1749081123465599 : Rat) / (3125000000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 74117 100000 25 1749081123465599 3125000000000000000 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                exact rat_div_pow_le_mul_pow_of_nat 32799 1000000 25 66 125 1 9 50 2 21 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                exact rat_div_pow_le_mul_pow_of_nat 9649 250000 25 66 125 1 9 50 2 20 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 21, rat_mul_pow (((31499 : Rat) / (40000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((31499 : Rat) / (40000 : Rat)) 3 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 1261 2500 21 31499 40000 15 32799 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((31499 : Rat) / (40000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 2, ← rat_pow_mul ((31499 : Rat) / (40000 : Rat)) 3 2, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 31499 40000 6 32799 1000000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 21, rat_mul_pow (((74117 : Rat) / (100000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((74117 : Rat) / (100000 : Rat)) 3 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 1261 2500 21 74117 100000 15 9649 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((74117 : Rat) / (100000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 2, ← rat_pow_mul ((74117 : Rat) / (100000 : Rat)) 3 2, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 74117 100000 6 9649 250000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((74117 : Rat) / (100000 : Rat)) ((174397 : Rat) / (250000 : Rat)) ((9649 : Rat) / (250000 : Rat)) ((5677 : Rat) / (125000 : Rat))
                (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
                (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
                (by dsimp only [sec8_dense_cert_10]; grind only)
                (rat_div_pos_of_nat 74117 100000 (by decide) (by decide))
                (rat_div_pos_of_nat 174397 250000 (by decide) (by decide))
                (rat_div_pos_of_nat 9649 250000 (by decide) (by decide))
                (rat_div_pos_of_nat 5677 125000 (by decide) (by decide))
                (by
                  have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1749081123465599 : Rat) / (3125000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 74117 100000 25 1749081123465599 3125000000000000000 (by decide) (by decide) (by decide))
                (by
                  have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1922240154688693301 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 174397 250000 25 1922240154688693301 15625000000000000000000 (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  exact rat_div_pow_le_mul_pow_of_nat 9649 250000 25 66 125 1 9 50 2 20 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  exact rat_div_pow_le_mul_pow_of_nat 5677 125000 25 66 125 1 9 50 2 19 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 21, rat_mul_pow (((74117 : Rat) / (100000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((74117 : Rat) / (100000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 1261 2500 21 74117 100000 15 9649 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((74117 : Rat) / (100000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 2, ← rat_pow_mul ((74117 : Rat) / (100000 : Rat)) 3 2, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 74117 100000 6 9649 250000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 21, rat_mul_pow (((174397 : Rat) / (250000 : Rat)) ^ 3) ((5677 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((174397 : Rat) / (250000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 1261 2500 21 174397 250000 15 5677 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((174397 : Rat) / (250000 : Rat)) ^ 3) ((5677 : Rat) / (125000 : Rat)) 2, ← rat_pow_mul ((174397 : Rat) / (250000 : Rat)) 3 2, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 174397 250000 6 5677 125000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (ConeSchedule.step sec8_dense_cert_7 ((999 : Rat) / (5000 : Rat)) ((174397 : Rat) / (250000 : Rat)) ((163517 : Rat) / (250000 : Rat)) ((5999 : Rat) / (500000 : Rat)) ((15143 : Rat) / (1000000 : Rat))
                  (by decide) (by dsimp only [sec8_dense_cert_7]; grind only)
                  (rat_div_pos_of_nat 999 5000 (by decide) (by decide))
                  (by dsimp only [sec8_dense_cert_7]; grind only)
                  (rat_div_pos_of_nat 174397 250000 (by decide) (by decide))
                  (rat_div_pos_of_nat 163517 250000 (by decide) (by decide))
                  (rat_div_pos_of_nat 5999 500000 (by decide) (by decide))
                  (rat_div_pos_of_nat 15143 1000000 (by decide) (by decide))
                  (by
                    have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1922240154688693301 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 174397 250000 25 1922240154688693301 15625000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    have hqp : (((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((1920317914534004607699 : Rat) / (78125000000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 163517 250000 25 1920317914534004607699 78125000000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    exact rat_div_pow_le_mul_pow_of_nat 5999 500000 25 66 125 2 11 50 3 19 (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    exact rat_div_pow_le_mul_pow_of_nat 15143 1000000 25 66 125 2 11 50 3 18 (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 21, rat_mul_pow (((174397 : Rat) / (250000 : Rat)) ^ 5) ((5999 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((174397 : Rat) / (250000 : Rat)) 5 5, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 66 125 42 174397 250000 25 5999 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 9, rat_mul_pow (((174397 : Rat) / (250000 : Rat)) ^ 5) ((5999 : Rat) / (500000 : Rat)) 2, ← rat_pow_mul ((174397 : Rat) / (250000 : Rat)) 5 2, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 66 125 18 174397 250000 10 5999 500000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 21, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 21, rat_mul_pow (((163517 : Rat) / (250000 : Rat)) ^ 5) ((15143 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((163517 : Rat) / (250000 : Rat)) 5 5, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 105 539 2000 25 66 125 42 163517 250000 25 15143 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_7]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 9, rat_mul_pow (((163517 : Rat) / (250000 : Rat)) ^ 5) ((15143 : Rat) / (1000000 : Rat)) 2, ← rat_pow_mul ((163517 : Rat) / (250000 : Rat)) 5 2, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 66 125 18 163517 250000 10 15143 1000000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (ConeSchedule.step sec8_dense_cert_9 ((999 : Rat) / (5000 : Rat)) ((163517 : Rat) / (250000 : Rat)) ((613263 : Rat) / (1000000 : Rat)) ((26721 : Rat) / (500000 : Rat)) ((62887 : Rat) / (1000000 : Rat))
                    (by decide) (by dsimp only [sec8_dense_cert_9]; grind only)
                    (rat_div_pos_of_nat 999 5000 (by decide) (by decide))
                    (by dsimp only [sec8_dense_cert_9]; grind only)
                    (rat_div_pos_of_nat 163517 250000 (by decide) (by decide))
                    (rat_div_pos_of_nat 613263 1000000 (by decide) (by decide))
                    (rat_div_pos_of_nat 26721 500000 (by decide) (by decide))
                    (rat_div_pos_of_nat 62887 1000000 (by decide) (by decide))
                    (by
                      have hqp : (((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((1920317914534004607699 : Rat) / (78125000000000000000000000 : Rat)) := by grind only
                      rw [hqp]
                      exact rat_div_pow_le_rat_of_nat 163517 250000 25 1920317914534004607699 78125000000000000000000000 (by decide) (by decide) (by decide))
                    (by
                      have hqp : ((((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((1918397596619470603091301 : Rat) / (390625000000000000000000000000 : Rat)) := by grind only
                      rw [hqp]
                      exact rat_div_pow_le_rat_of_nat 613263 1000000 25 1918397596619470603091301 390625000000000000000000000000 (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      exact rat_div_pow_le_mul_pow_of_nat 26721 500000 25 66 125 1 9 50 2 18 (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      exact rat_div_pow_le_mul_pow_of_nat 62887 1000000 25 66 125 1 9 50 2 17 (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((519 : Rat) / (1000 : Rat)) 1 21, rat_mul_pow (((163517 : Rat) / (250000 : Rat)) ^ 3) ((26721 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((163517 : Rat) / (250000 : Rat)) 3 5, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 519 1000 21 163517 250000 15 26721 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((519 : Rat) / (1000 : Rat)) 1 9, rat_mul_pow (((163517 : Rat) / (250000 : Rat)) ^ 3) ((26721 : Rat) / (500000 : Rat)) 2, ← rat_pow_mul ((163517 : Rat) / (250000 : Rat)) 3 2, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 519 1000 9 163517 250000 6 26721 500000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((519 : Rat) / (1000 : Rat)) 1 21, rat_mul_pow (((613263 : Rat) / (1000000 : Rat)) ^ 3) ((62887 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((613263 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 15 519 1000 21 613263 1000000 15 62887 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_dense_cert_9]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((519 : Rat) / (1000 : Rat)) 1 9, rat_mul_pow (((613263 : Rat) / (1000000 : Rat)) ^ 3) ((62887 : Rat) / (1000000 : Rat)) 2, ← rat_pow_mul ((613263 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
                      exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 519 1000 9 613263 1000000 6 62887 1000000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (ConeSchedule.finish sec8_end_cert_10 ((613263 : Rat) / (1000000 : Rat)) ((262643 : Rat) / (1000000 : Rat))
                      (by decide) (by rfl) (by dsimp only [sec8_end_cert_10]; grind only)
                      (rat_div_pos_of_nat 613263 1000000 (by decide) (by decide))
                      (rat_div_pos_of_nat 262643 1000000 (by decide) (by decide))
                      (by
                        have hqp : ((((((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) * ((999 : Rat) / (5000 : Rat))) = ((1918397596619470603091301 : Rat) / (390625000000000000000000000000 : Rat)) := by grind only
                        rw [hqp]
                        exact rat_div_pow_le_rat_of_nat 613263 1000000 25 1918397596619470603091301 390625000000000000000000000000 (by decide) (by decide) (by decide))
                      (by
                        dsimp only [sec8_end_cert_10]
                        exact rat_div_pow_le_of_nat 262643 1000000 25 7 50 17 (by decide) (by decide) (by decide))
                      (by
                        dsimp only [sec8_end_cert_10]
                        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 21, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 21, rat_mul_pow (((613263 : Rat) / (1000000 : Rat)) ^ 2 * ((262643 : Rat) / (1000000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 5, rat_mul_pow (((613263 : Rat) / (1000000 : Rat)) ^ 2) (((262643 : Rat) / (1000000 : Rat)) ^ 2) 5, ← rat_pow_mul ((613263 : Rat) / (1000000 : Rat)) 2 5, ← rat_pow_mul ((262643 : Rat) / (1000000 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 1 5, rat_mul_four_assoc]
                        exact rat_two_pow_le_four_pow_of_nat 781 1000 63 539 2000 15 521 1000 21 613263 1000000 10 262643 1000000 10 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                      (by
                        dsimp only [sec8_end_cert_10]
                        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 9, rat_mul_pow (((613263 : Rat) / (1000000 : Rat)) ^ 2 * ((262643 : Rat) / (1000000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 2, rat_mul_pow (((613263 : Rat) / (1000000 : Rat)) ^ 2) (((262643 : Rat) / (1000000 : Rat)) ^ 2) 2, ← rat_pow_mul ((613263 : Rat) / (1000000 : Rat)) 2 2, ← rat_pow_mul ((262643 : Rat) / (1000000 : Rat)) 2 2, ← rat_pow_mul ((66 : Rat) / 125) 1 2, rat_mul_four_assoc]
                        exact rat_two_pow_le_four_pow_of_nat 781 1000 27 539 2000 6 521 1000 9 613263 1000000 4 262643 1000000 4 66 125 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_14 : MidConeRunProp 9 2 24 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((470599 : Rat) / (500000 : Rat)) ((1449459 : Rat) / (488281250 : Rat)) ((1873 : Rat) / (500000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
      (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_5]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 470599 500000 (by decide) (by decide))
      (rat_div_pos_of_nat 1449459 488281250 (by decide) (by decide))
      (rat_div_pos_of_nat 1873 500000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) = ((1099 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 470599 500000 25 1099 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        exact rat_div_pow_le_mul_pow_of_nat 1449459 488281250 25 66 125 2 11 50 3 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        exact rat_div_pow_le_mul_pow_of_nat 1873 500000 25 66 125 2 11 50 3 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 5) ((1449459 : Rat) / (488281250 : Rat)) 2, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 5 2, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 1 1 10 1449459 488281250 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 5) ((1449459 : Rat) / (488281250 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 5 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 1 1 25 1449459 488281250 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((470599 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 2, ← rat_pow_mul ((470599 : Rat) / (500000 : Rat)) 5 2, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 470599 500000 10 1873 500000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((470599 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((470599 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 470599 500000 25 1873 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((470599 : Rat) / (500000 : Rat)) ((442927 : Rat) / (500000 : Rat)) ((1873 : Rat) / (500000 : Rat)) ((591 : Rat) / (125000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
        (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_5]; grind only)
        (rat_div_pos_of_nat 470599 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 442927 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 1873 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 591 125000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) = ((1099 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 470599 500000 25 1099 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1207801 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 442927 500000 25 1207801 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          exact rat_div_pow_le_mul_pow_of_nat 1873 500000 25 66 125 2 11 50 3 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          exact rat_div_pow_le_mul_pow_of_nat 591 125000 25 66 125 2 11 50 3 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((470599 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 2, ← rat_pow_mul ((470599 : Rat) / (500000 : Rat)) 5 2, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 470599 500000 10 1873 500000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((470599 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((470599 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 470599 500000 25 1873 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((442927 : Rat) / (500000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 2, ← rat_pow_mul ((442927 : Rat) / (500000 : Rat)) 5 2, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 442927 500000 10 591 125000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((442927 : Rat) / (500000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((442927 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 442927 500000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((442927 : Rat) / (500000 : Rat)) ((208441 : Rat) / (250000 : Rat)) ((591 : Rat) / (125000 : Rat)) ((373 : Rat) / (62500 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
          (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_5]; grind only)
          (rat_div_pos_of_nat 442927 500000 (by decide) (by decide))
          (rat_div_pos_of_nat 208441 250000 (by decide) (by decide))
          (rat_div_pos_of_nat 591 125000 (by decide) (by decide))
          (rat_div_pos_of_nat 373 62500 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1207801 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 442927 500000 25 1207801 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1327373299 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 208441 250000 25 1327373299 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            exact rat_div_pow_le_mul_pow_of_nat 591 125000 25 66 125 2 11 50 3 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            exact rat_div_pow_le_mul_pow_of_nat 373 62500 25 66 125 2 11 50 3 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((442927 : Rat) / (500000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 2, ← rat_pow_mul ((442927 : Rat) / (500000 : Rat)) 5 2, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 442927 500000 10 591 125000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((442927 : Rat) / (500000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((442927 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 442927 500000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 9, ← rat_pow_mul ((539 : Rat) / 2000) 5 2, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 9, rat_mul_pow (((208441 : Rat) / (250000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 2, ← rat_pow_mul ((208441 : Rat) / (250000 : Rat)) 5 2, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 45 539 2000 10 5129 10000 18 208441 250000 10 373 62500 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((208441 : Rat) / (250000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((208441 : Rat) / (250000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 208441 250000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((208441 : Rat) / (250000 : Rat)) ((784737 : Rat) / (1000000 : Rat)) ((27873 : Rat) / (1000000 : Rat)) ((32799 : Rat) / (1000000 : Rat))
            (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
            (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
            (by dsimp only [sec8_dense_cert_10]; grind only)
            (rat_div_pos_of_nat 208441 250000 (by decide) (by decide))
            (rat_div_pos_of_nat 784737 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 27873 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 32799 1000000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1327373299 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 208441 250000 25 1327373299 125000000000 (by decide) (by decide) (by decide))
            (by
              have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1458783255601 : Rat) / (625000000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 784737 1000000 25 1458783255601 625000000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              exact rat_div_pow_le_mul_pow_of_nat 27873 1000000 25 66 125 1 9 50 2 22 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              exact rat_div_pow_le_mul_pow_of_nat 32799 1000000 25 66 125 1 9 50 2 21 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((208441 : Rat) / (250000 : Rat)) ^ 3) ((27873 : Rat) / (1000000 : Rat)) 2, ← rat_pow_mul ((208441 : Rat) / (250000 : Rat)) 3 2, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 208441 250000 6 27873 1000000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((208441 : Rat) / (250000 : Rat)) ^ 3) ((27873 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((208441 : Rat) / (250000 : Rat)) 3 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 208441 250000 15 27873 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((784737 : Rat) / (1000000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 2, ← rat_pow_mul ((784737 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 784737 1000000 6 32799 1000000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((784737 : Rat) / (1000000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((784737 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 784737 1000000 15 32799 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((784737 : Rat) / (1000000 : Rat)) ((738593 : Rat) / (1000000 : Rat)) ((32799 : Rat) / (1000000 : Rat)) ((9649 : Rat) / (250000 : Rat))
              (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
              (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
              (by dsimp only [sec8_dense_cert_10]; grind only)
              (rat_div_pos_of_nat 784737 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 738593 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 32799 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 9649 250000 (by decide) (by decide))
              (by
                have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1458783255601 : Rat) / (625000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 784737 1000000 25 1458783255601 625000000000000 (by decide) (by decide) (by decide))
              (by
                have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1603202797905499 : Rat) / (3125000000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 738593 1000000 25 1603202797905499 3125000000000000000 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                exact rat_div_pow_le_mul_pow_of_nat 32799 1000000 25 66 125 1 9 50 2 21 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                exact rat_div_pow_le_mul_pow_of_nat 9649 250000 25 66 125 1 9 50 2 20 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((784737 : Rat) / (1000000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 2, ← rat_pow_mul ((784737 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 784737 1000000 6 32799 1000000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((784737 : Rat) / (1000000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((784737 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 784737 1000000 15 32799 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((738593 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 2, ← rat_pow_mul ((738593 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 738593 1000000 6 9649 250000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((738593 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((738593 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 738593 1000000 15 9649 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((738593 : Rat) / (1000000 : Rat)) ((347581 : Rat) / (500000 : Rat)) ((9649 : Rat) / (250000 : Rat)) ((5677 : Rat) / (125000 : Rat))
                (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
                (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
                (by dsimp only [sec8_dense_cert_10]; grind only)
                (rat_div_pos_of_nat 738593 1000000 (by decide) (by decide))
                (rat_div_pos_of_nat 347581 500000 (by decide) (by decide))
                (rat_div_pos_of_nat 9649 250000 (by decide) (by decide))
                (rat_div_pos_of_nat 5677 125000 (by decide) (by decide))
                (by
                  have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1603202797905499 : Rat) / (3125000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 738593 1000000 25 1603202797905499 3125000000000000000 (by decide) (by decide) (by decide))
                (by
                  have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1761919874898143401 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 347581 500000 25 1761919874898143401 15625000000000000000000 (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  exact rat_div_pow_le_mul_pow_of_nat 9649 250000 25 66 125 1 9 50 2 20 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  exact rat_div_pow_le_mul_pow_of_nat 5677 125000 25 66 125 1 9 50 2 19 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((738593 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 2, ← rat_pow_mul ((738593 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 738593 1000000 6 9649 250000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((738593 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((738593 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 738593 1000000 15 9649 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 9, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 3) ((5677 : Rat) / (125000 : Rat)) 2, ← rat_pow_mul ((347581 : Rat) / (500000 : Rat)) 3 2, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 27 539 2000 6 1261 2500 9 347581 500000 6 5677 125000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 3) ((5677 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((347581 : Rat) / (500000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 347581 500000 15 5677 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (ConeSchedule.step sec8_dense_cert_11 ((1099 : Rat) / (5000 : Rat)) ((347581 : Rat) / (500000 : Rat)) ((327143 : Rat) / (500000 : Rat)) ((43 : Rat) / (200000 : Rat)) ((21 : Rat) / (62500 : Rat))
                  (by decide) (by dsimp only [sec8_dense_cert_11]; grind only)
                  (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
                  (by dsimp only [sec8_dense_cert_11]; grind only)
                  (rat_div_pos_of_nat 347581 500000 (by decide) (by decide))
                  (rat_div_pos_of_nat 327143 500000 (by decide) (by decide))
                  (rat_div_pos_of_nat 43 200000 (by decide) (by decide))
                  (rat_div_pos_of_nat 21 62500 (by decide) (by decide))
                  (by
                    have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1761919874898143401 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 347581 500000 25 1761919874898143401 15625000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    have hqp : (((((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1936349942513059597699 : Rat) / (78125000000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 327143 500000 25 1936349942513059597699 78125000000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_11]
                    exact rat_div_pow_le_mul_pow_of_nat 43 200000 25 66 125 2 7 50 5 19 (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_11]
                    exact rat_div_pow_le_mul_pow_of_nat 21 62500 25 66 125 2 7 50 5 18 (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_11]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 7 9, ← rat_pow_mul ((539 : Rat) / 2000) 7 2, ← rat_pow_mul ((1297 : Rat) / (2500 : Rat)) 2 9, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 7) ((43 : Rat) / (200000 : Rat)) 2, ← rat_pow_mul ((347581 : Rat) / (500000 : Rat)) 7 2, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 14 1297 2500 18 347581 500000 14 43 200000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_11]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 7 24, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((1297 : Rat) / (2500 : Rat)) 2 24, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 7) ((43 : Rat) / (200000 : Rat)) 5, ← rat_pow_mul ((347581 : Rat) / (500000 : Rat)) 7 5, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 168 539 2000 35 1297 2500 48 347581 500000 35 43 200000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_11]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 7 9, ← rat_pow_mul ((539 : Rat) / 2000) 7 2, ← rat_pow_mul ((1297 : Rat) / (2500 : Rat)) 2 9, rat_mul_pow (((327143 : Rat) / (500000 : Rat)) ^ 7) ((21 : Rat) / (62500 : Rat)) 2, ← rat_pow_mul ((327143 : Rat) / (500000 : Rat)) 7 2, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 63 539 2000 14 1297 2500 18 327143 500000 14 21 62500 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_dense_cert_11]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 7 24, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((1297 : Rat) / (2500 : Rat)) 2 24, rat_mul_pow (((327143 : Rat) / (500000 : Rat)) ^ 7) ((21 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((327143 : Rat) / (500000 : Rat)) 7 5, rat_mul_three_assoc]
                    exact rat_two_pow_le_three_pow_of_nat 781 1000 168 539 2000 35 1297 2500 48 327143 500000 35 21 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (ConeSchedule.finish sec8_end_cert_10 ((327143 : Rat) / (500000 : Rat)) ((242779 : Rat) / (1000000 : Rat))
                    (by decide) (by rfl) (by dsimp only [sec8_end_cert_10]; grind only)
                    (rat_div_pos_of_nat 327143 500000 (by decide) (by decide))
                    (rat_div_pos_of_nat 242779 1000000 (by decide) (by decide))
                    (by
                      have hqp : (((((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1936349942513059597699 : Rat) / (78125000000000000000000000 : Rat)) := by grind only
                      rw [hqp]
                      exact rat_div_pow_le_rat_of_nat 327143 500000 25 1936349942513059597699 78125000000000000000000000 (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_end_cert_10]
                      exact rat_div_pow_le_of_nat 242779 1000000 25 7 50 18 (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_end_cert_10]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 9, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 9, rat_mul_pow (((327143 : Rat) / (500000 : Rat)) ^ 2 * ((242779 : Rat) / (1000000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 2, rat_mul_pow (((327143 : Rat) / (500000 : Rat)) ^ 2) (((242779 : Rat) / (1000000 : Rat)) ^ 2) 2, ← rat_pow_mul ((327143 : Rat) / (500000 : Rat)) 2 2, ← rat_pow_mul ((242779 : Rat) / (1000000 : Rat)) 2 2, ← rat_pow_mul ((66 : Rat) / 125) 1 2, rat_mul_four_assoc]
                      exact rat_two_pow_le_four_pow_of_nat 781 1000 27 539 2000 6 521 1000 9 327143 500000 4 242779 1000000 4 66 125 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                    (by
                      dsimp only [sec8_end_cert_10]
                      rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 24, rat_mul_pow (((327143 : Rat) / (500000 : Rat)) ^ 2 * ((242779 : Rat) / (1000000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 5, rat_mul_pow (((327143 : Rat) / (500000 : Rat)) ^ 2) (((242779 : Rat) / (1000000 : Rat)) ^ 2) 5, ← rat_pow_mul ((327143 : Rat) / (500000 : Rat)) 2 5, ← rat_pow_mul ((242779 : Rat) / (1000000 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 1 5, rat_mul_four_assoc]
                      exact rat_two_pow_le_four_pow_of_nat 781 1000 72 539 2000 15 521 1000 24 327143 500000 10 242779 1000000 10 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_15 : MidConeRunProp 24 5 26 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((470599 : Rat) / (500000 : Rat)) ((1449459 : Rat) / (488281250 : Rat)) ((1873 : Rat) / (500000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
      (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_5]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 470599 500000 (by decide) (by decide))
      (rat_div_pos_of_nat 1449459 488281250 (by decide) (by decide))
      (rat_div_pos_of_nat 1873 500000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) = ((1099 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 470599 500000 25 1099 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        exact rat_div_pow_le_mul_pow_of_nat 1449459 488281250 25 66 125 2 11 50 3 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        exact rat_div_pow_le_mul_pow_of_nat 1873 500000 25 66 125 2 11 50 3 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 5) ((1449459 : Rat) / (488281250 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 5 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 1 1 25 1449459 488281250 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 26, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 26, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 5) ((1449459 : Rat) / (488281250 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 5 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 130 539 2000 25 5129 10000 52 1 1 25 1449459 488281250 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((470599 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((470599 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 470599 500000 25 1873 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_5]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 5 26, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 26, rat_mul_pow (((470599 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((470599 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 130 539 2000 25 5129 10000 52 470599 500000 25 1873 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((470599 : Rat) / (500000 : Rat)) ((442927 : Rat) / (500000 : Rat)) ((1873 : Rat) / (500000 : Rat)) ((591 : Rat) / (125000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
        (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_5]; grind only)
        (rat_div_pos_of_nat 470599 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 442927 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 1873 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 591 125000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) = ((1099 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 470599 500000 25 1099 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1207801 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 442927 500000 25 1207801 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          exact rat_div_pow_le_mul_pow_of_nat 1873 500000 25 66 125 2 11 50 3 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          exact rat_div_pow_le_mul_pow_of_nat 591 125000 25 66 125 2 11 50 3 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((470599 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((470599 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 470599 500000 25 1873 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 26, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 26, rat_mul_pow (((470599 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((470599 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 130 539 2000 25 5129 10000 52 470599 500000 25 1873 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((442927 : Rat) / (500000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((442927 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 442927 500000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 26, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 26, rat_mul_pow (((442927 : Rat) / (500000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((442927 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 130 539 2000 25 5129 10000 52 442927 500000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((442927 : Rat) / (500000 : Rat)) ((208441 : Rat) / (250000 : Rat)) ((591 : Rat) / (125000 : Rat)) ((373 : Rat) / (62500 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
          (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_5]; grind only)
          (rat_div_pos_of_nat 442927 500000 (by decide) (by decide))
          (rat_div_pos_of_nat 208441 250000 (by decide) (by decide))
          (rat_div_pos_of_nat 591 125000 (by decide) (by decide))
          (rat_div_pos_of_nat 373 62500 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1207801 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 442927 500000 25 1207801 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1327373299 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 208441 250000 25 1327373299 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            exact rat_div_pow_le_mul_pow_of_nat 591 125000 25 66 125 2 11 50 3 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            exact rat_div_pow_le_mul_pow_of_nat 373 62500 25 66 125 2 11 50 3 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((442927 : Rat) / (500000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((442927 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 442927 500000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 26, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 26, rat_mul_pow (((442927 : Rat) / (500000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((442927 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 130 539 2000 25 5129 10000 52 442927 500000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 24, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 24, rat_mul_pow (((208441 : Rat) / (250000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((208441 : Rat) / (250000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 120 539 2000 25 5129 10000 48 208441 250000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_5]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 5 26, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 26, rat_mul_pow (((208441 : Rat) / (250000 : Rat)) ^ 5) ((373 : Rat) / (62500 : Rat)) 5, ← rat_pow_mul ((208441 : Rat) / (250000 : Rat)) 5 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 130 539 2000 25 5129 10000 52 208441 250000 25 373 62500 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((208441 : Rat) / (250000 : Rat)) ((784737 : Rat) / (1000000 : Rat)) ((27873 : Rat) / (1000000 : Rat)) ((32799 : Rat) / (1000000 : Rat))
            (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
            (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
            (by dsimp only [sec8_dense_cert_10]; grind only)
            (rat_div_pos_of_nat 208441 250000 (by decide) (by decide))
            (rat_div_pos_of_nat 784737 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 27873 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 32799 1000000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1327373299 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 208441 250000 25 1327373299 125000000000 (by decide) (by decide) (by decide))
            (by
              have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1458783255601 : Rat) / (625000000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 784737 1000000 25 1458783255601 625000000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              exact rat_div_pow_le_mul_pow_of_nat 27873 1000000 25 66 125 1 9 50 2 22 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              exact rat_div_pow_le_mul_pow_of_nat 32799 1000000 25 66 125 1 9 50 2 21 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((208441 : Rat) / (250000 : Rat)) ^ 3) ((27873 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((208441 : Rat) / (250000 : Rat)) 3 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 208441 250000 15 27873 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 26, rat_mul_pow (((208441 : Rat) / (250000 : Rat)) ^ 3) ((27873 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((208441 : Rat) / (250000 : Rat)) 3 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 1261 2500 26 208441 250000 15 27873 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((784737 : Rat) / (1000000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((784737 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 784737 1000000 15 32799 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 26, rat_mul_pow (((784737 : Rat) / (1000000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((784737 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 1261 2500 26 784737 1000000 15 32799 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((784737 : Rat) / (1000000 : Rat)) ((738593 : Rat) / (1000000 : Rat)) ((32799 : Rat) / (1000000 : Rat)) ((9649 : Rat) / (250000 : Rat))
              (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
              (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
              (by dsimp only [sec8_dense_cert_10]; grind only)
              (rat_div_pos_of_nat 784737 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 738593 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 32799 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 9649 250000 (by decide) (by decide))
              (by
                have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1458783255601 : Rat) / (625000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 784737 1000000 25 1458783255601 625000000000000 (by decide) (by decide) (by decide))
              (by
                have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1603202797905499 : Rat) / (3125000000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 738593 1000000 25 1603202797905499 3125000000000000000 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                exact rat_div_pow_le_mul_pow_of_nat 32799 1000000 25 66 125 1 9 50 2 21 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                exact rat_div_pow_le_mul_pow_of_nat 9649 250000 25 66 125 1 9 50 2 20 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((784737 : Rat) / (1000000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((784737 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 784737 1000000 15 32799 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 26, rat_mul_pow (((784737 : Rat) / (1000000 : Rat)) ^ 3) ((32799 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((784737 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 1261 2500 26 784737 1000000 15 32799 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((738593 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((738593 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 738593 1000000 15 9649 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 26, rat_mul_pow (((738593 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((738593 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 1261 2500 26 738593 1000000 15 9649 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((738593 : Rat) / (1000000 : Rat)) ((347581 : Rat) / (500000 : Rat)) ((9649 : Rat) / (250000 : Rat)) ((5677 : Rat) / (125000 : Rat))
                (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
                (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
                (by dsimp only [sec8_dense_cert_10]; grind only)
                (rat_div_pos_of_nat 738593 1000000 (by decide) (by decide))
                (rat_div_pos_of_nat 347581 500000 (by decide) (by decide))
                (rat_div_pos_of_nat 9649 250000 (by decide) (by decide))
                (rat_div_pos_of_nat 5677 125000 (by decide) (by decide))
                (by
                  have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1603202797905499 : Rat) / (3125000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 738593 1000000 25 1603202797905499 3125000000000000000 (by decide) (by decide) (by decide))
                (by
                  have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1761919874898143401 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 347581 500000 25 1761919874898143401 15625000000000000000000 (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  exact rat_div_pow_le_mul_pow_of_nat 9649 250000 25 66 125 1 9 50 2 20 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  exact rat_div_pow_le_mul_pow_of_nat 5677 125000 25 66 125 1 9 50 2 19 (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((738593 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((738593 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 738593 1000000 15 9649 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 26, rat_mul_pow (((738593 : Rat) / (1000000 : Rat)) ^ 3) ((9649 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((738593 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 1261 2500 26 738593 1000000 15 9649 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 24, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 3) ((5677 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((347581 : Rat) / (500000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 72 539 2000 15 1261 2500 24 347581 500000 15 5677 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_dense_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 26, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 3) ((5677 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((347581 : Rat) / (500000 : Rat)) 3 5, rat_mul_three_assoc]
                  exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 1261 2500 26 347581 500000 15 5677 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (ConeSchedule.finish sec8_end_cert_10 ((347581 : Rat) / (500000 : Rat)) ((224417 : Rat) / (1000000 : Rat))
                  (by decide) (by rfl) (by dsimp only [sec8_end_cert_10]; grind only)
                  (rat_div_pos_of_nat 347581 500000 (by decide) (by decide))
                  (rat_div_pos_of_nat 224417 1000000 (by decide) (by decide))
                  (by
                    have hqp : ((((((((1 : Rat) / (1 : Rat)) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1761919874898143401 : Rat) / (15625000000000000000000 : Rat)) := by grind only
                    rw [hqp]
                    exact rat_div_pow_le_rat_of_nat 347581 500000 25 1761919874898143401 15625000000000000000000 (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_end_cert_10]
                    exact rat_div_pow_le_of_nat 224417 1000000 25 7 50 19 (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_end_cert_10]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 3 24, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 24, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 2 * ((224417 : Rat) / (1000000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 5, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 2) (((224417 : Rat) / (1000000 : Rat)) ^ 2) 5, ← rat_pow_mul ((347581 : Rat) / (500000 : Rat)) 2 5, ← rat_pow_mul ((224417 : Rat) / (1000000 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 1 5, rat_mul_four_assoc]
                    exact rat_two_pow_le_four_pow_of_nat 781 1000 72 539 2000 15 521 1000 24 347581 500000 10 224417 1000000 10 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (by
                    dsimp only [sec8_end_cert_10]
                    rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 26, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 2 * ((224417 : Rat) / (1000000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 5, rat_mul_pow (((347581 : Rat) / (500000 : Rat)) ^ 2) (((224417 : Rat) / (1000000 : Rat)) ^ 2) 5, ← rat_pow_mul ((347581 : Rat) / (500000 : Rat)) 2 5, ← rat_pow_mul ((224417 : Rat) / (1000000 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 1 5, rat_mul_four_assoc]
                    exact rat_two_pow_le_four_pow_of_nat 781 1000 78 539 2000 15 521 1000 26 347581 500000 10 224417 1000000 10 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_16 : MidConeRunProp 26 5 28 5 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_12 ((1199 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((2673 : Rat) / (156250 : Rat)) ((2013 : Rat) / (100000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_12]; grind only)
      (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_12]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
      (rat_div_pos_of_nat 2673 156250 (by decide) (by decide))
      (rat_div_pos_of_nat 2013 100000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        exact rat_div_pow_le_mul_pow_of_nat 2673 156250 25 66 125 1 9 50 2 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        exact rat_div_pow_le_mul_pow_of_nat 2013 100000 25 66 125 1 9 50 2 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 26, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) ((2673 : Rat) / (156250 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 4899 10000 26 1 1 15 2673 156250 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 28, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) ((2673 : Rat) / (156250 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 84 539 2000 15 4899 10000 28 1 1 15 2673 156250 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 26, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 4899 10000 26 472241 500000 15 2013 100000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 28, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 84 539 2000 15 4899 10000 28 472241 500000 15 2013 100000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_5 ((1099 : Rat) / (5000 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((177789 : Rat) / (200000 : Rat)) ((1873 : Rat) / (500000 : Rat)) ((591 : Rat) / (125000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_5]; grind only)
        (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_5]; grind only)
        (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 177789 200000 (by decide) (by decide))
        (rat_div_pos_of_nat 1873 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 591 125000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1317701 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 177789 200000 25 1317701 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          exact rat_div_pow_le_mul_pow_of_nat 1873 500000 25 66 125 2 11 50 3 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          exact rat_div_pow_le_mul_pow_of_nat 591 125000 25 66 125 2 11 50 3 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 26, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 26, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 130 539 2000 25 5129 10000 52 472241 500000 25 1873 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 28, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 28, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 5) ((1873 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 140 539 2000 25 5129 10000 56 472241 500000 25 1873 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 26, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 26, rat_mul_pow (((177789 : Rat) / (200000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((177789 : Rat) / (200000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 130 539 2000 25 5129 10000 52 177789 200000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_5]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 5 28, ← rat_pow_mul ((539 : Rat) / 2000) 5 5, ← rat_pow_mul ((5129 : Rat) / (10000 : Rat)) 2 28, rat_mul_pow (((177789 : Rat) / (200000 : Rat)) ^ 5) ((591 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((177789 : Rat) / (200000 : Rat)) 5 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 140 539 2000 25 5129 10000 56 177789 200000 25 591 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_10 ((1099 : Rat) / (5000 : Rat)) ((177789 : Rat) / (200000 : Rat)) ((836673 : Rat) / (1000000 : Rat)) ((23687 : Rat) / (1000000 : Rat)) ((27873 : Rat) / (1000000 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_10]; grind only)
          (rat_div_pos_of_nat 1099 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_10]; grind only)
          (rat_div_pos_of_nat 177789 200000 (by decide) (by decide))
          (rat_div_pos_of_nat 836673 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 23687 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 27873 1000000 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1317701 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 177789 200000 25 1317701 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1448153399 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 836673 1000000 25 1448153399 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_10]
            exact rat_div_pow_le_mul_pow_of_nat 23687 1000000 25 66 125 1 9 50 2 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_10]
            exact rat_div_pow_le_mul_pow_of_nat 27873 1000000 25 66 125 1 9 50 2 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_10]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 26, rat_mul_pow (((177789 : Rat) / (200000 : Rat)) ^ 3) ((23687 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((177789 : Rat) / (200000 : Rat)) 3 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 1261 2500 26 177789 200000 15 23687 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_10]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 28, rat_mul_pow (((177789 : Rat) / (200000 : Rat)) ^ 3) ((23687 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((177789 : Rat) / (200000 : Rat)) 3 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 84 539 2000 15 1261 2500 28 177789 200000 15 23687 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_10]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 26, rat_mul_pow (((836673 : Rat) / (1000000 : Rat)) ^ 3) ((27873 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((836673 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 78 539 2000 15 1261 2500 26 836673 1000000 15 27873 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_10]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((1261 : Rat) / (2500 : Rat)) 1 28, rat_mul_pow (((836673 : Rat) / (1000000 : Rat)) ^ 3) ((27873 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((836673 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 84 539 2000 15 1261 2500 28 836673 1000000 15 27873 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.step sec8_dense_cert_13 ((1199 : Rat) / (5000 : Rat)) ((836673 : Rat) / (1000000 : Rat)) ((790223 : Rat) / (1000000 : Rat)) ((7 : Rat) / (125000 : Rat)) ((11 : Rat) / (125000 : Rat))
            (by decide) (by dsimp only [sec8_dense_cert_13]; grind only)
            (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
            (by dsimp only [sec8_dense_cert_13]; grind only)
            (rat_div_pos_of_nat 836673 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 790223 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 7 125000 (by decide) (by decide))
            (rat_div_pos_of_nat 11 125000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) = ((1448153399 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 836673 1000000 25 1448153399 125000000000 (by decide) (by decide) (by decide))
            (by
              have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1736335925401 : Rat) / (625000000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 790223 1000000 25 1736335925401 625000000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              exact rat_div_pow_le_mul_pow_of_nat 7 125000 25 66 125 2 7 50 5 22 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              exact rat_div_pow_le_mul_pow_of_nat 11 125000 25 66 125 2 7 50 5 21 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 7 26, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 26, rat_mul_pow (((836673 : Rat) / (1000000 : Rat)) ^ 7) ((7 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((836673 : Rat) / (1000000 : Rat)) 7 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 182 539 2000 35 2521 5000 52 836673 1000000 35 7 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 7 28, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 28, rat_mul_pow (((836673 : Rat) / (1000000 : Rat)) ^ 7) ((7 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((836673 : Rat) / (1000000 : Rat)) 7 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 196 539 2000 35 2521 5000 56 836673 1000000 35 7 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 7 26, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 26, rat_mul_pow (((790223 : Rat) / (1000000 : Rat)) ^ 7) ((11 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((790223 : Rat) / (1000000 : Rat)) 7 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 182 539 2000 35 2521 5000 52 790223 1000000 35 11 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 7 28, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 28, rat_mul_pow (((790223 : Rat) / (1000000 : Rat)) ^ 7) ((11 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((790223 : Rat) / (1000000 : Rat)) 7 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 196 539 2000 35 2521 5000 56 790223 1000000 35 11 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (ConeSchedule.step sec8_dense_cert_13 ((1199 : Rat) / (5000 : Rat)) ((790223 : Rat) / (1000000 : Rat)) ((46647 : Rat) / (62500 : Rat)) ((11 : Rat) / (125000 : Rat)) ((69 : Rat) / (500000 : Rat))
              (by decide) (by dsimp only [sec8_dense_cert_13]; grind only)
              (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
              (by dsimp only [sec8_dense_cert_13]; grind only)
              (rat_div_pos_of_nat 790223 1000000 (by decide) (by decide))
              (rat_div_pos_of_nat 46647 62500 (by decide) (by decide))
              (rat_div_pos_of_nat 11 125000 (by decide) (by decide))
              (rat_div_pos_of_nat 69 500000 (by decide) (by decide))
              (by
                have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1736335925401 : Rat) / (625000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 790223 1000000 25 1736335925401 625000000000000 (by decide) (by decide) (by decide))
              (by
                have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((2081866774555799 : Rat) / (3125000000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 46647 62500 25 2081866774555799 3125000000000000000 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_13]
                exact rat_div_pow_le_mul_pow_of_nat 11 125000 25 66 125 2 7 50 5 21 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_13]
                exact rat_div_pow_le_mul_pow_of_nat 69 500000 25 66 125 2 7 50 5 20 (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_13]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 7 26, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 26, rat_mul_pow (((790223 : Rat) / (1000000 : Rat)) ^ 7) ((11 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((790223 : Rat) / (1000000 : Rat)) 7 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 182 539 2000 35 2521 5000 52 790223 1000000 35 11 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_13]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 7 28, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 28, rat_mul_pow (((790223 : Rat) / (1000000 : Rat)) ^ 7) ((11 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((790223 : Rat) / (1000000 : Rat)) 7 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 196 539 2000 35 2521 5000 56 790223 1000000 35 11 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_13]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 7 26, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 26, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 7) ((69 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 7 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 182 539 2000 35 2521 5000 52 46647 62500 35 69 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_dense_cert_13]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 7 28, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 28, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 7) ((69 : Rat) / (500000 : Rat)) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 7 5, rat_mul_three_assoc]
                exact rat_two_pow_le_three_pow_of_nat 781 1000 196 539 2000 35 2521 5000 56 46647 62500 35 69 500000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (ConeSchedule.finish sec8_end_cert_10 ((46647 : Rat) / (62500 : Rat)) ((51861 : Rat) / (250000 : Rat))
                (by decide) (by rfl) (by dsimp only [sec8_end_cert_10]; grind only)
                (rat_div_pos_of_nat 46647 62500 (by decide) (by decide))
                (rat_div_pos_of_nat 51861 250000 (by decide) (by decide))
                (by
                  have hqp : (((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1099 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((2081866774555799 : Rat) / (3125000000000000000 : Rat)) := by grind only
                  rw [hqp]
                  exact rat_div_pow_le_rat_of_nat 46647 62500 25 2081866774555799 3125000000000000000 (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_end_cert_10]
                  exact rat_div_pow_le_of_nat 51861 250000 25 7 50 20 (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_end_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 26, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 26, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 2 * ((51861 : Rat) / (250000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 5, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 2) (((51861 : Rat) / (250000 : Rat)) ^ 2) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 2 5, ← rat_pow_mul ((51861 : Rat) / (250000 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 1 5, rat_mul_four_assoc]
                  exact rat_two_pow_le_four_pow_of_nat 781 1000 78 539 2000 15 521 1000 26 46647 62500 10 51861 250000 10 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (by
                  dsimp only [sec8_end_cert_10]
                  rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 28, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 2 * ((51861 : Rat) / (250000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 5, rat_mul_pow (((46647 : Rat) / (62500 : Rat)) ^ 2) (((51861 : Rat) / (250000 : Rat)) ^ 2) 5, ← rat_pow_mul ((46647 : Rat) / (62500 : Rat)) 2 5, ← rat_pow_mul ((51861 : Rat) / (250000 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 1 5, rat_mul_four_assoc]
                  exact rat_two_pow_le_four_pow_of_nat 781 1000 84 539 2000 15 521 1000 28 46647 62500 10 51861 250000 10 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_17 : MidConeRunProp 28 5 6 1 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_12 ((1199 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((2673 : Rat) / (156250 : Rat)) ((2013 : Rat) / (100000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_12]; grind only)
      (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_12]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
      (rat_div_pos_of_nat 2673 156250 (by decide) (by decide))
      (rat_div_pos_of_nat 2013 100000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        exact rat_div_pow_le_mul_pow_of_nat 2673 156250 25 66 125 1 9 50 2 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        exact rat_div_pow_le_mul_pow_of_nat 2013 100000 25 66 125 1 9 50 2 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 28, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) ((2673 : Rat) / (156250 : Rat)) 5, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 84 539 2000 15 4899 10000 28 1 1 15 2673 156250 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 6, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) ((2673 : Rat) / (156250 : Rat)) 1, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 4899 10000 6 1 1 3 2673 156250 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 28, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 5, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 84 539 2000 15 4899 10000 28 472241 500000 15 2013 100000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 6, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 1, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 4899 10000 6 472241 500000 3 2013 100000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_12 ((1199 : Rat) / (5000 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((2013 : Rat) / (100000 : Rat)) ((23687 : Rat) / (1000000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_12]; grind only)
        (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_12]; grind only)
        (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
        (rat_div_pos_of_nat 2013 100000 (by decide) (by decide))
        (rat_div_pos_of_nat 23687 1000000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          exact rat_div_pow_le_mul_pow_of_nat 2013 100000 25 66 125 1 9 50 2 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          exact rat_div_pow_le_mul_pow_of_nat 23687 1000000 25 66 125 1 9 50 2 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 28, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 5, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 84 539 2000 15 4899 10000 28 472241 500000 15 2013 100000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 6, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 1, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 4899 10000 6 472241 500000 3 2013 100000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 28, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 3) ((23687 : Rat) / (1000000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 3 5, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 84 539 2000 15 4899 10000 28 892047 1000000 15 23687 1000000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 6, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 3) ((23687 : Rat) / (1000000 : Rat)) 1, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 4899 10000 6 892047 1000000 3 23687 1000000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_13 ((1199 : Rat) / (5000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((842523 : Rat) / (1000000 : Rat)) ((9 : Rat) / (250000 : Rat)) ((7 : Rat) / (125000 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_13]; grind only)
          (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_13]; grind only)
          (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 842523 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 9 250000 (by decide) (by decide))
          (rat_div_pos_of_nat 7 125000 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1723683599 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 842523 1000000 25 1723683599 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_13]
            exact rat_div_pow_le_mul_pow_of_nat 9 250000 25 66 125 2 7 50 5 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_13]
            exact rat_div_pow_le_mul_pow_of_nat 7 125000 25 66 125 2 7 50 5 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_13]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 7 28, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 28, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 7) ((9 : Rat) / (250000 : Rat)) 5, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 7 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 196 539 2000 35 2521 5000 56 892047 1000000 35 9 250000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_13]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 7 6, ← rat_pow_mul ((539 : Rat) / 2000) 7 1, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 6, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 7) ((9 : Rat) / (250000 : Rat)) 1, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 7 1, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 42 539 2000 7 2521 5000 12 892047 1000000 7 9 250000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_13]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 7 28, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 28, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 7) ((7 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 7 5, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 196 539 2000 35 2521 5000 56 842523 1000000 35 7 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_13]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 7 6, ← rat_pow_mul ((539 : Rat) / 2000) 7 1, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 6, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 7) ((7 : Rat) / (125000 : Rat)) 1, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 7 1, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 42 539 2000 7 2521 5000 12 842523 1000000 7 7 125000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.step sec8_dense_cert_13 ((1199 : Rat) / (5000 : Rat)) ((842523 : Rat) / (1000000 : Rat)) ((198937 : Rat) / (250000 : Rat)) ((7 : Rat) / (125000 : Rat)) ((11 : Rat) / (125000 : Rat))
            (by decide) (by dsimp only [sec8_dense_cert_13]; grind only)
            (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
            (by dsimp only [sec8_dense_cert_13]; grind only)
            (rat_div_pos_of_nat 842523 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 198937 250000 (by decide) (by decide))
            (rat_div_pos_of_nat 7 125000 (by decide) (by decide))
            (rat_div_pos_of_nat 11 125000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1723683599 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 842523 1000000 25 1723683599 125000000000 (by decide) (by decide) (by decide))
            (by
              have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((2066696635201 : Rat) / (625000000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 198937 250000 25 2066696635201 625000000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              exact rat_div_pow_le_mul_pow_of_nat 7 125000 25 66 125 2 7 50 5 22 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              exact rat_div_pow_le_mul_pow_of_nat 11 125000 25 66 125 2 7 50 5 21 (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 7 28, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 28, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 7) ((7 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 7 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 196 539 2000 35 2521 5000 56 842523 1000000 35 7 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 7 6, ← rat_pow_mul ((539 : Rat) / 2000) 7 1, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 6, rat_mul_pow (((842523 : Rat) / (1000000 : Rat)) ^ 7) ((7 : Rat) / (125000 : Rat)) 1, ← rat_pow_mul ((842523 : Rat) / (1000000 : Rat)) 7 1, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 42 539 2000 7 2521 5000 12 842523 1000000 7 7 125000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 7 28, ← rat_pow_mul ((539 : Rat) / 2000) 7 5, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 28, rat_mul_pow (((198937 : Rat) / (250000 : Rat)) ^ 7) ((11 : Rat) / (125000 : Rat)) 5, ← rat_pow_mul ((198937 : Rat) / (250000 : Rat)) 7 5, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 196 539 2000 35 2521 5000 56 198937 250000 35 11 125000 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_dense_cert_13]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 7 6, ← rat_pow_mul ((539 : Rat) / 2000) 7 1, ← rat_pow_mul ((2521 : Rat) / (5000 : Rat)) 2 6, rat_mul_pow (((198937 : Rat) / (250000 : Rat)) ^ 7) ((11 : Rat) / (125000 : Rat)) 1, ← rat_pow_mul ((198937 : Rat) / (250000 : Rat)) 7 1, rat_mul_three_assoc]
              exact rat_two_pow_le_three_pow_of_nat 781 1000 42 539 2000 7 2521 5000 12 198937 250000 7 11 125000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (ConeSchedule.finish sec8_end_cert_10 ((198937 : Rat) / (250000 : Rat)) ((38351 : Rat) / (200000 : Rat))
              (by decide) (by rfl) (by dsimp only [sec8_end_cert_10]; grind only)
              (rat_div_pos_of_nat 198937 250000 (by decide) (by decide))
              (rat_div_pos_of_nat 38351 200000 (by decide) (by decide))
              (by
                have hqp : ((((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((2066696635201 : Rat) / (625000000000000 : Rat)) := by grind only
                rw [hqp]
                exact rat_div_pow_le_rat_of_nat 198937 250000 25 2066696635201 625000000000000 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_end_cert_10]
                exact rat_div_pow_le_of_nat 38351 200000 25 7 50 21 (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_end_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 28, ← rat_pow_mul ((539 : Rat) / 2000) 3 5, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 28, rat_mul_pow (((198937 : Rat) / (250000 : Rat)) ^ 2 * ((38351 : Rat) / (200000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 5, rat_mul_pow (((198937 : Rat) / (250000 : Rat)) ^ 2) (((38351 : Rat) / (200000 : Rat)) ^ 2) 5, ← rat_pow_mul ((198937 : Rat) / (250000 : Rat)) 2 5, ← rat_pow_mul ((38351 : Rat) / (200000 : Rat)) 2 5, ← rat_pow_mul ((66 : Rat) / 125) 1 5, rat_mul_four_assoc]
                exact rat_two_pow_le_four_pow_of_nat 781 1000 84 539 2000 15 521 1000 28 198937 250000 10 38351 200000 10 66 125 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (by
                dsimp only [sec8_end_cert_10]
                rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 6, rat_mul_pow (((198937 : Rat) / (250000 : Rat)) ^ 2 * ((38351 : Rat) / (200000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 1, rat_mul_pow (((198937 : Rat) / (250000 : Rat)) ^ 2) (((38351 : Rat) / (200000 : Rat)) ^ 2) 1, ← rat_pow_mul ((198937 : Rat) / (250000 : Rat)) 2 1, ← rat_pow_mul ((38351 : Rat) / (200000 : Rat)) 2 1, ← rat_pow_mul ((66 : Rat) / 125) 1 1, rat_mul_four_assoc]
                exact rat_two_pow_le_four_pow_of_nat 781 1000 18 539 2000 3 521 1000 6 198937 250000 2 38351 200000 2 66 125 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_18 : MidConeRunProp 6 1 13 2 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_12 ((1199 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((2673 : Rat) / (156250 : Rat)) ((2013 : Rat) / (100000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_12]; grind only)
      (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_12]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
      (rat_div_pos_of_nat 2673 156250 (by decide) (by decide))
      (rat_div_pos_of_nat 2013 100000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        exact rat_div_pow_le_mul_pow_of_nat 2673 156250 25 66 125 1 9 50 2 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        exact rat_div_pow_le_mul_pow_of_nat 2013 100000 25 66 125 1 9 50 2 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 6, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) ((2673 : Rat) / (156250 : Rat)) 1, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 4899 10000 6 1 1 3 2673 156250 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 13, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) ((2673 : Rat) / (156250 : Rat)) 2, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 2, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 4899 10000 13 1 1 6 2673 156250 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 6, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 1, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 4899 10000 6 472241 500000 3 2013 100000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_12]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 13, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 2, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 2, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 4899 10000 13 472241 500000 6 2013 100000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_12 ((1199 : Rat) / (5000 : Rat)) ((472241 : Rat) / (500000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((2013 : Rat) / (100000 : Rat)) ((23687 : Rat) / (1000000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_12]; grind only)
        (rat_div_pos_of_nat 1199 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_12]; grind only)
        (rat_div_pos_of_nat 472241 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
        (rat_div_pos_of_nat 2013 100000 (by decide) (by decide))
        (rat_div_pos_of_nat 23687 1000000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) = ((1199 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 472241 500000 25 1199 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          exact rat_div_pow_le_mul_pow_of_nat 2013 100000 25 66 125 1 9 50 2 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          exact rat_div_pow_le_mul_pow_of_nat 23687 1000000 25 66 125 1 9 50 2 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 6, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 1, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 4899 10000 6 472241 500000 3 2013 100000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 13, rat_mul_pow (((472241 : Rat) / (500000 : Rat)) ^ 3) ((2013 : Rat) / (100000 : Rat)) 2, ← rat_pow_mul ((472241 : Rat) / (500000 : Rat)) 3 2, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 4899 10000 13 472241 500000 6 2013 100000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 6, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 3) ((23687 : Rat) / (1000000 : Rat)) 1, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 4899 10000 6 892047 1000000 3 23687 1000000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_12]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((4899 : Rat) / (10000 : Rat)) 1 13, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 3) ((23687 : Rat) / (1000000 : Rat)) 2, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 4899 10000 13 892047 1000000 6 23687 1000000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.step sec8_dense_cert_14 ((1299 : Rat) / (5000 : Rat)) ((892047 : Rat) / (1000000 : Rat)) ((845227 : Rat) / (1000000 : Rat)) ((14917 : Rat) / (1000000 : Rat)) ((1791 : Rat) / (100000 : Rat))
          (by decide) (by dsimp only [sec8_dense_cert_14]; grind only)
          (rat_div_pos_of_nat 1299 5000 (by decide) (by decide))
          (by dsimp only [sec8_dense_cert_14]; grind only)
          (rat_div_pos_of_nat 892047 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 845227 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 14917 1000000 (by decide) (by decide))
          (rat_div_pos_of_nat 1791 100000 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) = ((1437601 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 892047 1000000 25 1437601 25000000 (by decide) (by decide) (by decide))
          (by
            have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1299 : Rat) / (5000 : Rat))) = ((1867443699 : Rat) / (125000000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 845227 1000000 25 1867443699 125000000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_14]
            exact rat_div_pow_le_mul_pow_of_nat 14917 1000000 25 66 125 1 7 50 2 23 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_14]
            exact rat_div_pow_le_mul_pow_of_nat 1791 100000 25 66 125 1 7 50 2 22 (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_14]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 6, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 3) ((14917 : Rat) / (1000000 : Rat)) 1, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 66 125 6 892047 1000000 3 14917 1000000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_14]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 13, rat_mul_pow (((892047 : Rat) / (1000000 : Rat)) ^ 3) ((14917 : Rat) / (1000000 : Rat)) 2, ← rat_pow_mul ((892047 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 66 125 13 892047 1000000 6 14917 1000000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_14]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 6, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 3) ((1791 : Rat) / (100000 : Rat)) 1, ← rat_pow_mul ((845227 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 18 539 2000 3 66 125 6 845227 1000000 3 1791 100000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_dense_cert_14]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 13, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 3) ((1791 : Rat) / (100000 : Rat)) 2, ← rat_pow_mul ((845227 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 66 125 13 845227 1000000 6 1791 100000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (ConeSchedule.finish sec8_end_cert_10 ((845227 : Rat) / (1000000 : Rat)) ((44313 : Rat) / (250000 : Rat))
            (by decide) (by rfl) (by dsimp only [sec8_end_cert_10]; grind only)
            (rat_div_pos_of_nat 845227 1000000 (by decide) (by decide))
            (rat_div_pos_of_nat 44313 250000 (by decide) (by decide))
            (by
              have hqp : (((((1 : Rat) / (1 : Rat)) * ((1199 : Rat) / (5000 : Rat))) * ((1199 : Rat) / (5000 : Rat))) * ((1299 : Rat) / (5000 : Rat))) = ((1867443699 : Rat) / (125000000000 : Rat)) := by grind only
              rw [hqp]
              exact rat_div_pow_le_rat_of_nat 845227 1000000 25 1867443699 125000000000 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_end_cert_10]
              exact rat_div_pow_le_of_nat 44313 250000 25 7 50 22 (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_end_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 6, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 6, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 2 * ((44313 : Rat) / (250000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 1, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 2) (((44313 : Rat) / (250000 : Rat)) ^ 2) 1, ← rat_pow_mul ((845227 : Rat) / (1000000 : Rat)) 2 1, ← rat_pow_mul ((44313 : Rat) / (250000 : Rat)) 2 1, ← rat_pow_mul ((66 : Rat) / 125) 1 1, rat_mul_four_assoc]
              exact rat_two_pow_le_four_pow_of_nat 781 1000 18 539 2000 3 521 1000 6 845227 1000000 2 44313 250000 2 66 125 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by
              dsimp only [sec8_end_cert_10]
              rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 13, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 2 * ((44313 : Rat) / (250000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 2, rat_mul_pow (((845227 : Rat) / (1000000 : Rat)) ^ 2) (((44313 : Rat) / (250000 : Rat)) ^ 2) 2, ← rat_pow_mul ((845227 : Rat) / (1000000 : Rat)) 2 2, ← rat_pow_mul ((44313 : Rat) / (250000 : Rat)) 2 2, ← rat_pow_mul ((66 : Rat) / 125) 1 2, rat_mul_four_assoc]
              exact rat_two_pow_le_four_pow_of_nat 781 1000 39 539 2000 6 521 1000 13 845227 1000000 4 44313 250000 4 66 125 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_cone_run_19 : MidConeRunProp 13 2 7 1 :=
  coneSchedule_sound (by grind only) (by grind only) sec8_admissible_sym_528 (by decide) (by grind only)
    (ConeSchedule.step sec8_dense_cert_14 ((1299 : Rat) / (5000 : Rat)) ((1 : Rat) / (1 : Rat)) ((947513 : Rat) / (1000000 : Rat)) ((1617 : Rat) / (156250 : Rat)) ((1553 : Rat) / (125000 : Rat))
      (by decide) (by dsimp only [sec8_dense_cert_14]; grind only)
      (rat_div_pos_of_nat 1299 5000 (by decide) (by decide))
      (by dsimp only [sec8_dense_cert_14]; grind only)
      (rat_div_pos_of_nat 1 1 (by decide) (by decide))
      (rat_div_pos_of_nat 947513 1000000 (by decide) (by decide))
      (rat_div_pos_of_nat 1617 156250 (by decide) (by decide))
      (rat_div_pos_of_nat 1553 125000 (by decide) (by decide))
      (by
        have hqp : ((1 : Rat) / (1 : Rat)) = ((1 : Rat) / (1 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 1 1 25 1 1 (by decide) (by decide) (by decide))
      (by
        have hqp : (((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) = ((1299 : Rat) / (5000 : Rat)) := by grind only
        rw [hqp]
        exact rat_div_pow_le_rat_of_nat 947513 1000000 25 1299 5000 (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_14]
        exact rat_div_pow_le_mul_pow_of_nat 1617 156250 25 66 125 1 7 50 2 25 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_14]
        exact rat_div_pow_le_mul_pow_of_nat 1553 125000 25 66 125 1 7 50 2 24 (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_14]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 13, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) ((1617 : Rat) / (156250 : Rat)) 2, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 2, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 66 125 13 1 1 6 1617 156250 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_14]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 7, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 7, rat_mul_pow (((1 : Rat) / (1 : Rat)) ^ 3) ((1617 : Rat) / (156250 : Rat)) 1, ← rat_pow_mul ((1 : Rat) / (1 : Rat)) 3 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 21 539 2000 3 66 125 7 1 1 3 1617 156250 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_14]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 13, rat_mul_pow (((947513 : Rat) / (1000000 : Rat)) ^ 3) ((1553 : Rat) / (125000 : Rat)) 2, ← rat_pow_mul ((947513 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 66 125 13 947513 1000000 6 1553 125000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by
        dsimp only [sec8_dense_cert_14]
        rw [← rat_pow_mul ((781 : Rat) / 1000) 3 7, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 7, rat_mul_pow (((947513 : Rat) / (1000000 : Rat)) ^ 3) ((1553 : Rat) / (125000 : Rat)) 1, ← rat_pow_mul ((947513 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
        exact rat_two_pow_le_three_pow_of_nat 781 1000 21 539 2000 3 66 125 7 947513 1000000 3 1553 125000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (ConeSchedule.step sec8_dense_cert_14 ((1299 : Rat) / (5000 : Rat)) ((947513 : Rat) / (1000000 : Rat)) ((448891 : Rat) / (500000 : Rat)) ((1553 : Rat) / (125000 : Rat)) ((14917 : Rat) / (1000000 : Rat))
        (by decide) (by dsimp only [sec8_dense_cert_14]; grind only)
        (rat_div_pos_of_nat 1299 5000 (by decide) (by decide))
        (by dsimp only [sec8_dense_cert_14]; grind only)
        (rat_div_pos_of_nat 947513 1000000 (by decide) (by decide))
        (rat_div_pos_of_nat 448891 500000 (by decide) (by decide))
        (rat_div_pos_of_nat 1553 125000 (by decide) (by decide))
        (rat_div_pos_of_nat 14917 1000000 (by decide) (by decide))
        (by
          have hqp : (((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) = ((1299 : Rat) / (5000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 947513 1000000 25 1299 5000 (by decide) (by decide) (by decide))
        (by
          have hqp : ((((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) * ((1299 : Rat) / (5000 : Rat))) = ((1687401 : Rat) / (25000000 : Rat)) := by grind only
          rw [hqp]
          exact rat_div_pow_le_rat_of_nat 448891 500000 25 1687401 25000000 (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_14]
          exact rat_div_pow_le_mul_pow_of_nat 1553 125000 25 66 125 1 7 50 2 24 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_14]
          exact rat_div_pow_le_mul_pow_of_nat 14917 1000000 25 66 125 1 7 50 2 23 (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_14]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 13, rat_mul_pow (((947513 : Rat) / (1000000 : Rat)) ^ 3) ((1553 : Rat) / (125000 : Rat)) 2, ← rat_pow_mul ((947513 : Rat) / (1000000 : Rat)) 3 2, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 66 125 13 947513 1000000 6 1553 125000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_14]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 7, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 7, rat_mul_pow (((947513 : Rat) / (1000000 : Rat)) ^ 3) ((1553 : Rat) / (125000 : Rat)) 1, ← rat_pow_mul ((947513 : Rat) / (1000000 : Rat)) 3 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 21 539 2000 3 66 125 7 947513 1000000 3 1553 125000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_14]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 13, rat_mul_pow (((448891 : Rat) / (500000 : Rat)) ^ 3) ((14917 : Rat) / (1000000 : Rat)) 2, ← rat_pow_mul ((448891 : Rat) / (500000 : Rat)) 3 2, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 39 539 2000 6 66 125 13 448891 500000 6 14917 1000000 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by
          dsimp only [sec8_dense_cert_14]
          rw [← rat_pow_mul ((781 : Rat) / 1000) 3 7, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 1 7, rat_mul_pow (((448891 : Rat) / (500000 : Rat)) ^ 3) ((14917 : Rat) / (1000000 : Rat)) 1, ← rat_pow_mul ((448891 : Rat) / (500000 : Rat)) 3 1, rat_mul_three_assoc]
          exact rat_two_pow_le_three_pow_of_nat 781 1000 21 539 2000 3 66 125 7 448891 500000 3 14917 1000000 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (ConeSchedule.finish sec8_end_cert_10 ((448891 : Rat) / (500000 : Rat)) ((81923 : Rat) / (500000 : Rat))
          (by decide) (by rfl) (by dsimp only [sec8_end_cert_10]; grind only)
          (rat_div_pos_of_nat 448891 500000 (by decide) (by decide))
          (rat_div_pos_of_nat 81923 500000 (by decide) (by decide))
          (by
            have hqp : ((((1 : Rat) / (1 : Rat)) * ((1299 : Rat) / (5000 : Rat))) * ((1299 : Rat) / (5000 : Rat))) = ((1687401 : Rat) / (25000000 : Rat)) := by grind only
            rw [hqp]
            exact rat_div_pow_le_rat_of_nat 448891 500000 25 1687401 25000000 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_end_cert_10]
            exact rat_div_pow_le_of_nat 81923 500000 25 7 50 23 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_end_cert_10]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 13, ← rat_pow_mul ((539 : Rat) / 2000) 3 2, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 13, rat_mul_pow (((448891 : Rat) / (500000 : Rat)) ^ 2 * ((81923 : Rat) / (500000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 2, rat_mul_pow (((448891 : Rat) / (500000 : Rat)) ^ 2) (((81923 : Rat) / (500000 : Rat)) ^ 2) 2, ← rat_pow_mul ((448891 : Rat) / (500000 : Rat)) 2 2, ← rat_pow_mul ((81923 : Rat) / (500000 : Rat)) 2 2, ← rat_pow_mul ((66 : Rat) / 125) 1 2, rat_mul_four_assoc]
            exact rat_two_pow_le_four_pow_of_nat 781 1000 39 539 2000 6 521 1000 13 448891 500000 4 81923 500000 4 66 125 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_end_cert_10]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 3 7, ← rat_pow_mul ((539 : Rat) / 2000) 3 1, ← rat_pow_mul ((521 : Rat) / (1000 : Rat)) 1 7, rat_mul_pow (((448891 : Rat) / (500000 : Rat)) ^ 2 * ((81923 : Rat) / (500000 : Rat)) ^ 2) (((66 : Rat) / 125) ^ 1) 1, rat_mul_pow (((448891 : Rat) / (500000 : Rat)) ^ 2) (((81923 : Rat) / (500000 : Rat)) ^ 2) 1, ← rat_pow_mul ((448891 : Rat) / (500000 : Rat)) 2 1, ← rat_pow_mul ((81923 : Rat) / (500000 : Rat)) 2 1, ← rat_pow_mul ((66 : Rat) / 125) 1 1, rat_mul_four_assoc]
            exact rat_two_pow_le_four_pow_of_nat 781 1000 21 539 2000 3 521 1000 7 448891 500000 2 81923 500000 2 66 125 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))
    (rat_pow_pos (by grind only) 25) (rat_pow_le_one (by grind only) (by grind only) 25)

private theorem sec8_all_mid_cones : MidConeRunProp 12 7 7 1 :=
  (merge_mid_cone_runs sec8_cone_run_1 (merge_mid_cone_runs sec8_cone_run_2 (merge_mid_cone_runs sec8_cone_run_3 (merge_mid_cone_runs sec8_cone_run_4 (merge_mid_cone_runs sec8_cone_run_5 (merge_mid_cone_runs sec8_cone_run_6 (merge_mid_cone_runs sec8_cone_run_7 (merge_mid_cone_runs sec8_cone_run_8 (merge_mid_cone_runs sec8_cone_run_9 (merge_mid_cone_runs sec8_cone_run_10 (merge_mid_cone_runs sec8_cone_run_11 (merge_mid_cone_runs sec8_cone_run_12 (merge_mid_cone_runs sec8_cone_run_13 (merge_mid_cone_runs sec8_cone_run_14 (merge_mid_cone_runs sec8_cone_run_15 (merge_mid_cone_runs sec8_cone_run_16 (merge_mid_cone_runs sec8_cone_run_17 (merge_mid_cone_runs sec8_cone_run_18 sec8_cone_run_19))))))))))))))))))

/-- **Section 8, Step 3 (`sec8_admissible_descent_781`, Kim–Liu lines 978–980):**
    Multi-stage retained-set weighted blue descent proves that both $(781/1000, 539/2000) = (0.781, 0.2695)$
    and $(539/2000, 781/1000) = (0.2695, 0.781)$ are admissible pairs. -/
theorem sec8_admissible_descent_781 :
    AdmissiblePair ((781 : Rat) / 1000) ((539 : Rat) / 2000) ∧
    AdmissiblePair ((539 : Rat) / 2000) ((781 : Rat) / 1000) := by
  have hadm_528 := sec8_admissible_sym_528
  have hadm_781 : AdmissiblePair ((781 : Rat) / 1000) ((539 : Rat) / 2000) := by
    rcases hadm_528 with ⟨_, _, _, _, C_low, hClow1, hRam528⟩
    have hadm_528_copy := sec8_admissible_sym_528
    have hadm_high_in : AdmissiblePair sec8_desc_high_cert.lam ((66 : Rat) / 125) :=
      admissible_mono_left sec8_desc_high_cert.h_param.2.2.2.2.1
        (by dsimp only [sec8_desc_high_cert]; grind only) hadm_528_copy
    obtain ⟨p_hi', C_high, _, hp_hi_lt, hChigh_ge, hCor_hi⟩ :=
      corollary_4_3_pair_bound sec8_desc_high_cert hadm_high_in
    change p_hi' < (73 : Rat) / 100 at hp_hi_lt
    have hChigh1 : 1 ≤ C_high := by
      have hp := rat_pow_le_pow (by grind only) (by grind only : (1 : Rat) ≤ 3) (7)
      rw [rat_one_pow] at hp; exact Rat.le_trans hp hChigh_ge
    obtain ⟨C_mid, hCmid1, hRunMid⟩ := sec8_all_mid_cones
    let C_tot : Rat := C_low + C_high + C_mid + ((640000000 : Rat) + 2)
    have hCtot1 : 1 ≤ C_tot := by dsimp only [C_tot]; grind only
    refine lemma_4_6_max_deg_admissible (C := C_tot)
      (by grind only) (by grind only) (by grind only) (by grind only) hCtot1 ?_
    intro N i j hi2 hj2 hN_bound G _hred_deg hblue_deg
    have hi1 : 1 ≤ i := by omega
    have hj1 : 1 ≤ j := by omega
    have hN_large : (640000000 : Rat) ≤ (N : Rat) := by
      have hσ_le1 : ((781 : Rat) / 1000) ^ i ≤ 1 := rat_pow_le_one (by grind only) (by grind only) i
      have hτ_le1 : ((539 : Rat) / 2000) ^ j ≤ 1 := rat_pow_le_one (by grind only) (by grind only) j
      have hm1 := rat_mul_le_mul_left hσ_le1 (nat_cast_nonneg N)
      have hm2 := rat_mul_le_mul_right hm1 (rat_pow_nonneg (by grind only : (0 : Rat) ≤ (539 : Rat) / 2000) j)
      rw [Rat.mul_one] at hm2
      have hm3 := rat_mul_le_mul_left hτ_le1 (nat_cast_nonneg N)
      rw [Rat.mul_one] at hm3
      have hle_N : (N : Rat) * ((781 : Rat) / 1000) ^ i * ((539 : Rat) / 2000) ^ j ≤ (N : Rat) :=
        Rat.le_trans hm2 hm3
      dsimp only [C_tot] at hN_bound
      grind only
    have hN_ge2 : 2 ≤ N := by
      exact Classical.byContradiction fun hlt => by
        have hle1 : (N : Rat) ≤ 1 := by exact_mod_cast (by omega : N ≤ 1)
        grind only
    by_cases hlow : 7 * i ≤ 12 * j
    · have hc_low := rat_pow_cone_le
        (A := (781 : Rat) / 1000) (B := (539 : Rat) / 2000)
        (C := (66 : Rat) / 125) (D := (66 : Rat) / 125)
        (by grind only) (by grind only) (by grind only) (by grind only)
        (an := 0) (ad := 1) (bn := 12) (bd := 7) (by decide)
        (by simp [Rat.pow_zero]; grind only)
        (rat_two_pow_le_two_pow_of_nat 781 1000 12 539 2000 7 66 125 12 66 125 7
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (by omega) hlow
      have hm := rat_mul_le_mul_left hc_low (nat_cast_nonneg N)
      rw [rat_mul_three_assoc, rat_mul_three_assoc] at hm
      exact hRam528 N i j hi1 hj1
        (Rat.le_trans (by dsimp only [C_tot]; grind only : C_low ≤ C_tot) (Rat.le_trans hN_bound hm)) G
    · by_cases hhigh : 7 * j ≤ i
      · have hblue_dens_le : graphRedDensity G.compl ≤ (539 : Rat) / 2000 := by
          unfold graphRedDensity orderedRedEdges
          have hden_nat : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
          have hden_pos : (0 : Rat) < ((N * (N - 1) : Nat) : Rat) := by exact_mod_cast hden_nat
          rw [rat_div_le_iff hden_pos, sumFinNat_toRat]
          have hsum_b : sumFinRat N (fun v => ((maskCard (fun u => G.compl.adj v u) : Nat) : Rat)) ≤
              sumFinRat N (fun _ => ((539 : Rat) / 2000) * (((N - 1 : Nat) : Rat))) :=
            sumFinRat_le (fun v => rat_le_of_lt (hblue_deg v))
          rw [sumFinRat_const] at hsum_b
          have hcast_nn : ((N * (N - 1) : Nat) : Rat) = (N : Rat) * (((N - 1 : Nat) : Rat)) := by exact_mod_cast rfl
          unfold maskCard at hsum_b
          rw [hcast_nn]
          grind only
        have hsum_d := graphRedDensity_add_compl hN_ge2 G
        have hdens_hi : p_hi' ≤ graphRedDensity G := by grind only
        have hCh_le : C_high ≤ C_tot ^ (7) := by
          have hp : (1 : Rat) ^ (6) ≤ C_tot ^ (6) :=
            rat_pow_le_pow (by grind only) hCtot1 (6)
          rw [rat_one_pow] at hp
          have hm := rat_mul_le_mul_left hp (by grind only : 0 ≤ C_tot)
          have heqC : C_tot ^ (7) = C_tot ^ 1 * C_tot ^ (6) :=
            rat_pow_add C_tot 1 (6)
          rw [rat_pow_one_eq] at heqC
          dsimp only [C_tot] at hm heqC ⊢; grind only
        have hpN := Rat.le_trans hCh_le (rat_pow_le_pow (by grind only) hN_bound (7))
        rw [rat_mul_pow, rat_mul_pow,
            ← rat_pow_mul ((781 : Rat) / 1000) i (7), Nat.mul_comm i (7),
            rat_pow_mul ((781 : Rat) / 1000) (7) i,
            ← rat_pow_mul ((539 : Rat) / 2000) j (7), Nat.mul_comm j (7),
            rat_pow_mul ((539 : Rat) / 2000) (7) j] at hpN
        have hray := rat_pow_ray_ge_int
          (A := ((781 : Rat) / 1000) ^ (7)) (B := ((539 : Rat) / 2000) ^ (7))
          (C := sec8_desc_high_cert.lam ^ (2))
          (D := ((66 : Rat) / 125) ^ (2) * sec8_desc_high_cert.mu ^ (5))
          (rat_pow_pos (by grind only) _) (rat_pow_pos (by grind only) _)
          (rat_pow_pos sec8_desc_high_cert.h_param.2.2.2.2.1 _)
          (Rat.mul_pos (rat_pow_pos (by grind only) _) (rat_pow_pos sec8_desc_high_cert.h_param.2.2.1 _))
          (m := 7)
          (by
            dsimp only [sec8_desc_high_cert]
            exact rat_div_pow_le_of_nat 781 1000 7 66 125 2 (by decide) (by decide) (by decide))
          (by
            dsimp only [sec8_desc_high_cert]
            rw [← rat_pow_mul ((781 : Rat) / 1000) 7 7, ← rat_pow_mul ((66 : Rat) / (125 : Rat)) 2 7, rat_mul_three_assoc]
            exact rat_two_pow_le_three_pow_of_nat 781 1000 49 539 2000 7
              66 125 14 66 125 2 11 100 5
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hhigh
        have hm := rat_mul_le_mul_left hray (rat_pow_nonneg (nat_cast_nonneg N) (7))
        rw [rat_mul_three_assoc, rat_mul_three_assoc, ← rat_pow_mul sec8_desc_high_cert.lam (2) i] at hm
        exact hCor_hi N i j hi1 hj1 (Rat.le_trans hpN hm) G hdens_hi
      · have hmin_vertex_red : ∀ x : Fin N,
            ((1461 : Rat) / 2000) * (((N - 1 : Nat) : Rat)) ≤
              ((maskCard (fun y => G.adj x y) : Nat) : Rat) := by
          intro x
          have hpart := vertex_red_add_blue_deg (by omega : 1 ≤ N) G x
          have hpart_r : ((maskCard (fun y => G.adj x y) : Nat) : Rat) +
              ((maskCard (fun y => G.compl.adj x y) : Nat) : Rat) = (((N - 1 : Nat) : Rat)) := by
            exact_mod_cast hpart
          have hbx := hblue_deg x
          grind only
        have h160_eq : (160 : Rat) / (((1 : Rat) / 2000) * ((1 : Rat) / 2000)) = (640000000 : Rat) := by
          grind only
        obtain ⟨X_0, Y, hdisj, _hX0_pos, hY_pos, hX0_quarter, hY_third, hmin_deg0⟩ :=
          retained_set_cut_exists G (p_0 := (1461 : Rat) / 2000) (ε := (1 : Rat) / 2000)
            (by grind only) (by grind only) (by grind only)
            (by rw [h160_eq]; exact hN_large) hmin_vertex_red
        have hmin_deg : ∀ X' : Fin N → Bool, SubMask X' X_0 → 1 ≤ maskCard X' →
            ((73 : Rat) / 100) ≤ bipRedDensity G X' Y := by
          intro X' hsub hX'
          have h0 := hmin_deg0 X' hsub hX'
          have h73 : (1461 : Rat) / 2000 - (1 : Rat) / 2000 = (73 : Rat) / 100 := by grind only
          rw [h73] at h0
          exact h0
        let L_0 : Rat := (N : Rat) / 4
        have hL0_pos : 0 < L_0 := by dsimp only [L_0]; grind only
        have hL0_25 : (((1 : Rat) / 4) ^ 25) * (N : Rat) ^ 25 * ((1 : Rat) / (1 : Rat)) ^ j ≤ L_0 ^ 25 := by
          dsimp only [L_0]
          have h11 : ((1 : Rat) / (1 : Rat)) = 1 := by grind only
          rw [h11, rat_one_pow, Rat.mul_one, ← rat_mul_pow ((1 : Rat) / 4) (N : Rat) 25]
          have hN4 : ((1 : Rat) / 4) * (N : Rat) = (N : Rat) / 4 := by grind only
          rw [hN4]
          exact Rat.le_refl
        have hcont0 : HasCliqueIn G.compl X_0 (j - stepAt25 0 j) → HasClique G.compl j := by
          intro hcl
          have hs0 : stepAt25 0 j = 0 := by unfold stepAt25; simp
          rw [hs0, Nat.sub_zero] at hcl
          exact hasClique_of_hasCliqueIn hcl
        exact hRunMid G X_0 Y hi1 hj1 (by omega) (by omega) hdisj hY_pos hY_third hmin_deg
          hL0_pos hX0_quarter hL0_25 hcont0 (Rat.le_trans (by dsimp only [C_tot]; grind only : C_mid ≤ C_tot) hN_bound)
  exact ⟨hadm_781, admissible_symm hadm_781⟩

/-- **Main Section 8 Improvement Theorem (`kim_liu_section_8_ramsey_3_499`, Kim–Liu lines 978–980):**
    Carrying out the retained-set weighted blue descent sketched in Section 8 of Kim & Liu (`arXiv:2612.22375`)
    improves Theorem 1.1 from $R(k, k) \le 3.546^k$ to
    $$R(k, k) \le 3.499^k \qquad (\text{for all sufficiently large } k).$$ -/
theorem kim_liu_section_8_ramsey_3_499 :
    ∃ K₀ : Nat, 1 ≤ K₀ ∧
      ∀ (k N : Nat), K₀ ≤ k →
        1000 ^ k * N ≥ 3499 ^ k →
        ∀ G : SimpleGraph N, HasClique G k ∨ HasClique G.compl k := by
  have hadm : AdmissiblePair sec8_diag_3499_cert.lam ((781 : Rat) / 1000) :=
    sec8_admissible_descent_781.2
  refine diagonal_bound_of_cert sec8_diag_3499_cert rfl hadm (num := 3499) (den := 1000)
    (by decide) (by decide) ?_
  change (1 : Rat) < (((3499 : Rat) / 1000) ^ 8) *
    (((539 : Rat) / 2000) ^ 5 * (((781 : Rat) / 1000) ^ 5 * ((119 : Rat) / 250) ^ 3))
  rw [rat_div_pow 3499 1000 (by grind only) 8,
      rat_div_pow 539 2000 (by grind only) 5,
      rat_div_pow 781 1000 (by grind only) 5,
      rat_div_pow 119 250 (by grind only) 3]
  have hnum : ((3499 : Rat) ^ 8 / (1000 : Rat) ^ 8) *
      (((539 : Rat) ^ 5 / (2000 : Rat) ^ 5) * (((781 : Rat) ^ 5 / (1000 : Rat) ^ 5) * ((119 : Rat) ^ 3 / (250 : Rat) ^ 3))) =
      ((3499 ^ 8 * 539 ^ 5 * 781 ^ 5 * 119 ^ 3 : Nat) : Rat) /
        ((1000 ^ 8 * 2000 ^ 5 * 1000 ^ 5 * 250 ^ 3 : Nat) : Rat) := by
    have hc1 : ((3499 ^ 8 * 539 ^ 5 * 781 ^ 5 * 119 ^ 3 : Nat) : Rat) =
        (3499 : Rat) ^ 8 * (539 : Rat) ^ 5 * (781 : Rat) ^ 5 * (119 : Rat) ^ 3 := by exact_mod_cast rfl
    have hc2 : ((1000 ^ 8 * 2000 ^ 5 * 1000 ^ 5 * 250 ^ 3 : Nat) : Rat) =
        (1000 : Rat) ^ 8 * (2000 : Rat) ^ 5 * (1000 : Rat) ^ 5 * (250 : Rat) ^ 3 := by exact_mod_cast rfl
    rw [hc1, hc2]; grind only
  rw [hnum]
  have hden_pos : (0 : Rat) < ((1000 ^ 8 * 2000 ^ 5 * 1000 ^ 5 * 250 ^ 3 : Nat) : Rat) := by
    exact_mod_cast (by decide : 0 < 1000 ^ 8 * 2000 ^ 5 * 1000 ^ 5 * 250 ^ 3)
  rw [rat_lt_div_iff hden_pos, Rat.one_mul]
  exact_mod_cast (by decide : 1000 ^ 8 * 2000 ^ 5 * 1000 ^ 5 * 250 ^ 3 < 3499 ^ 8 * 539 ^ 5 * 781 ^ 5 * 119 ^ 3)

end KimLiuRamsey
