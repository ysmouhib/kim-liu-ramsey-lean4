import KimLiuRamsey.GraphRamsey
import KimLiuRamsey.KappaWitness

/-!
# KimLiuRamsey.WeightedPotential

Pure-kernel (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms)
formalization of Section 5 of Jaehoon Kim and Hong Liu, *"Reading books with weights improves
Ramsey upper bounds"* (`arXiv:2612.22375`, Dec 14, 2026):

- Root-free rational potential `xiVal` (`\Xi(u, v) = \Phi(P, Q)^{d_1}`) and constructive witness
  predicate `HasPotentialAtLeast`, avoiding compactness, real numbers, and fractional roots.
- Uniform-weight lower bound (**Equation (6)**, `uniform_potential_lower`).
- One-side Hölder optimization (**Equation (8)**, `optRowProfile`, `optColProfile`),
  partition subadditivity (**Equation (9)**, `partition_subadditivity_multicolor` &
  `pivot_deletion_red_upper`), and singleton row potential (**Equation (10)**).
- Quantitative Sinkhorn ascent & stationary block reweighting (**Claim 5.2**, `(M1)`–`(M3)`).
- One-step weighted-book pivot dichotomy (**Claim 5.1**, `claim_5_1_pivot_dichotomy`).
-/

namespace KimLiuRamsey

/-! ## Section 1: Elementary Rational Power, Ceiling, and Mask Helpers -/

theorem rat_zero_pow {d : Nat} (hd : 1 ≤ d) : (0 : Rat) ^ d = 0 := by
  cases d with
  | zero => omega
  | succ k => rw [Rat.pow_succ]; grind only

theorem rat_eq_zero_of_pow_eq_zero {a : Rat} {d : Nat} (ha : 0 ≤ a) (h : a ^ d = 0) : a = 0 := by
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < a := by grind only
    have hp := rat_pow_pos hpos d
    grind only

theorem rat_exists_nat_gt (q : Rat) : ∃ K : Nat, q < (K : Rat) := by
  let K : Nat := q.ceil.natAbs + 1
  have h1 : q ≤ (q.ceil : Rat) := Rat.le_ceil
  have h2 : q.ceil < ((q.ceil.natAbs + 1 : Nat) : Int) := by omega
  have h3 : (q.ceil : Rat) < ((q.ceil.natAbs + 1 : Nat) : Rat) := by exact_mod_cast h2
  exact ⟨K, by dsimp only [K]; grind only⟩

theorem exp_split_d1 {d1 d2 : Nat} (hd1 : 1 ≤ d1) : d1 * d2 = d2 * (d1 - 1) + d2 := by
  cases d1 with
  | zero => omega
  | succ k =>
    have hk : k + 1 - 1 = k := by omega
    rw [hk, Nat.succ_mul, Nat.mul_comm k d2]

theorem exp_split_d2 {d1 d2 : Nat} (hd2 : 1 ≤ d2) : d1 * d2 = d1 * (d2 - 1) + d1 := by
  cases d2 with
  | zero => omega
  | succ k =>
    have hk : k + 1 - 1 = k := by omega
    rw [hk, Nat.mul_succ]

theorem posPart_pow_mul_self {d : Nat} (hd : 2 ≤ d) (c : Rat) :
    posPart c ^ (d - 1) * c = posPart c ^ d := by
  by_cases hc : 0 ≤ c
  · rw [posPart_of_nonneg hc]
    have hd1 : d = (d - 1) + 1 := by omega
    conv => rhs; rw [hd1]
    rw [Rat.pow_succ]
  · have hcle : c ≤ 0 := by grind only
    rw [posPart_of_le_zero hcle, rat_zero_pow (by omega), rat_zero_pow (by omega)]
    grind only

theorem rat_min_exists (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    ∃ m : Rat, 0 < m ∧ m ≤ a ∧ m ≤ b := by
  by_cases h : a ≤ b
  · exact ⟨a, ha, Rat.le_refl, h⟩
  · exact ⟨b, hb, by grind only, Rat.le_refl⟩

theorem posPart_pow_succ_mul_self {d : Nat} (hd : 1 ≤ d) (c : Rat) :
    posPart c ^ d * c = posPart c ^ (d + 1) := by
  have h := posPart_pow_mul_self (d := d + 1) (by omega) c
  have h1 : d + 1 - 1 = d := by omega
  rw [h1] at h
  exact h

theorem maskCard_toRat {N : Nat} (S : Fin N → Bool) :
    ((maskCard S : Nat) : Rat) = sumFinRat N (fun x => if S x then 1 else 0) := by
  unfold maskCard
  rw [sumFinNat_toRat]
  apply sumFinRat_congr; intro x
  cases S x <;> exact_mod_cast rfl

theorem maskCard_mono {N : Nat} {A B : Fin N → Bool} (h : SubMask A B) :
    maskCard A ≤ maskCard B := by
  unfold maskCard
  apply sumFinNat_le; intro x
  cases hAx : A x
  · simp
  · simp [h x hAx]

/-! ## Section 2: Root-Free Profiles, Bilinear Kernel, and Potential `xiVal` -/

def chi {N : Nat} (G : SimpleGraph N) (x y : Fin N) : Rat :=
  if G.adj x y then 1 else 0

def normPow {N : Nat} (d : Nat) (u : Fin N → Rat) : Rat :=
  sumFinRat N (fun x => u x ^ d)

def restrictProfile {N : Nat} (S : Fin N → Bool) (u : Fin N → Rat) : Fin N → Rat :=
  fun x => if S x then u x else 0

def IsProfile {N : Nat} (X : Fin N → Bool) (d : Nat) (u : Fin N → Rat) : Prop :=
  (∀ x, 0 ≤ u x) ∧ (∀ x, X x = false → u x = 0) ∧ 0 < normPow d u

def blockBilin {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 d2 : Nat)
    (S T : Fin N → Bool) (u v : Fin N → Rat) : Rat :=
  sumFinRat N (fun x => sumFinRat N (fun y =>
    if S x && T y then u x ^ (d1 - 1) * v y ^ (d2 - 1) * (chi G x y - p_star) else 0))

def rowScore {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d2 : Nat)
    (T : Fin N → Bool) (v : Fin N → Rat) (x : Fin N) : Rat :=
  sumFinRat N (fun y => if T y then v y ^ (d2 - 1) * (chi G x y - p_star) else 0)

def colScore {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 : Nat)
    (S : Fin N → Bool) (u : Fin N → Rat) (y : Fin N) : Rat :=
  sumFinRat N (fun x => if S x then u x ^ (d1 - 1) * (chi G x y - p_star) else 0)

def xiVal {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 d2 : Nat)
    (X Y : Fin N → Bool) (u v : Fin N → Rat) : Rat :=
  posPart (blockBilin G p_star d1 d2 X Y u v) ^ (d1 * d2) /
    (normPow d1 u ^ (d2 * (d1 - 1)) * normPow d2 v ^ (d1 * (d2 - 1)))

def HasPotentialAtLeast {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 d2 : Nat)
    (X Y : Fin N → Bool) (target : Rat) : Prop :=
  ∃ u v : Fin N → Rat, IsProfile X d1 u ∧ IsProfile Y d2 v ∧
    target ≤ xiVal G p_star d1 d2 X Y u v

def blueNbrMask {N : Nat} (G : SimpleGraph N) (X : Fin N → Bool) (v : Fin N) : Fin N → Bool :=
  fun x => X x && decide (x ≠ v) && !G.adj v x

def redNbrMask {N : Nat} (G : SimpleGraph N) (X : Fin N → Bool) (v : Fin N) : Fin N → Bool :=
  fun x => X x && G.adj v x

def redPageMask {N : Nat} (G : SimpleGraph N) (Y : Fin N → Bool) (v : Fin N) : Fin N → Bool :=
  fun y => Y y && G.adj v y

theorem hasPotentialAtLeast_mono {N : Nat} {G : SimpleGraph N} {p_star : Rat} {d1 d2 : Nat}
    {X Y : Fin N → Bool} {t1 t2 : Rat} (h : t1 ≤ t2)
    (hp : HasPotentialAtLeast G p_star d1 d2 X Y t2) :
    HasPotentialAtLeast G p_star d1 d2 X Y t1 := by
  obtain ⟨u, v, hu, hv, hxi⟩ := hp
  exact ⟨u, v, hu, hv, Rat.le_trans h hxi⟩

theorem normPow_nonneg {N d : Nat} {u : Fin N → Rat} (hu : ∀ x, 0 ≤ u x) :
    0 ≤ normPow d u :=
  sumFinRat_nonneg (fun x => rat_pow_nonneg (hu x) d)

theorem restrictProfile_nonneg {N : Nat} (S : Fin N → Bool) {u : Fin N → Rat}
    (hu : ∀ x, 0 ≤ u x) (x : Fin N) : 0 ≤ restrictProfile S u x := by
  unfold restrictProfile
  split
  · exact hu x
  · grind only

theorem normPow_restrict_eq {N d : Nat} (hd : 1 ≤ d) (S : Fin N → Bool) (u : Fin N → Rat) :
    normPow d (restrictProfile S u) = sumFinRat N (fun x => if S x then u x ^ d else 0) := by
  unfold normPow restrictProfile
  apply sumFinRat_congr; intro x
  cases S x
  · simp [rat_zero_pow hd]
  · simp

theorem maskCard_pos_of_isProfile {N d : Nat} (hd : 1 ≤ d) {X : Fin N → Bool} {u : Fin N → Rat}
    (hu : IsProfile X d u) : 1 ≤ maskCard X := by
  obtain ⟨x, hxpos⟩ := sumFinRat_exists_pos hu.2.2
  cases hXx : X x
  · rw [hu.2.1 x hXx, rat_zero_pow hd] at hxpos
    grind only
  · exact maskCard_pos_of_mem hXx

theorem xiVal_nonneg {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 d2 : Nat)
    (X Y : Fin N → Bool) {u v : Fin N → Rat}
    (hu : IsProfile X d1 u) (hv : IsProfile Y d2 v) :
    0 ≤ xiVal G p_star d1 d2 X Y u v := by
  unfold xiVal
  have hnum : 0 ≤ posPart (blockBilin G p_star d1 d2 X Y u v) ^ (d1 * d2) :=
    rat_pow_nonneg (posPart_nonneg _) _
  have hden : 0 < normPow d1 u ^ (d2 * (d1 - 1)) * normPow d2 v ^ (d1 * (d2 - 1)) :=
    Rat.mul_pos (rat_pow_pos hu.2.2 _) (rat_pow_pos hv.2.2 _)
  exact rat_div_nonneg hnum hden

theorem blockBilin_eq_sum_row {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 d2 : Nat)
    (S T : Fin N → Bool) (u v : Fin N → Rat) :
    blockBilin G p_star d1 d2 S T u v =
      sumFinRat N (fun x => if S x then u x ^ (d1 - 1) * rowScore G p_star d2 T v x else 0) := by
  unfold blockBilin rowScore
  apply sumFinRat_congr; intro x
  cases hSx : S x
  · have h0 : (fun y : Fin N =>
        if (false && T y) = true then u x ^ (d1 - 1) * v y ^ (d2 - 1) * (chi G x y - p_star) else 0) =
        fun _ => 0 := by
      funext y; simp
    rw [h0, sumFinRat_const]; grind only
  · simp only [Bool.true_and, ↓reduceIte, ← sumFinRat_mul_left]
    apply sumFinRat_congr; intro y
    cases T y <;> simp <;> grind only

theorem blockBilin_eq_sum_col {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 d2 : Nat)
    (S T : Fin N → Bool) (u v : Fin N → Rat) :
    blockBilin G p_star d1 d2 S T u v =
      sumFinRat N (fun y => if T y then v y ^ (d2 - 1) * colScore G p_star d1 S u y else 0) := by
  unfold blockBilin colScore
  rw [sumFinRat_swap]
  apply sumFinRat_congr; intro y
  cases hTy : T y
  · have h0 : (fun x : Fin N =>
        if (S x && false) = true then u x ^ (d1 - 1) * v y ^ (d2 - 1) * (chi G x y - p_star) else 0) =
        fun _ => 0 := by
      funext x; simp
    rw [h0, sumFinRat_const]; grind only
  · simp only [Bool.and_true, ↓reduceIte, ← sumFinRat_mul_left]
    apply sumFinRat_congr; intro x
    cases S x <;> simp <;> grind only

theorem blockBilin_restrict_self {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 d2 : Nat)
    (S T : Fin N → Bool) (u v : Fin N → Rat) :
    blockBilin G p_star d1 d2 S T (restrictProfile S u) (restrictProfile T v) =
      blockBilin G p_star d1 d2 S T u v := by
  unfold blockBilin restrictProfile
  apply sumFinRat_congr; intro x; apply sumFinRat_congr; intro y
  cases S x <;> cases T y <;> simp

theorem blockBilin_split_left {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 d2 : Nat)
    (X A T : Fin N → Bool) (u v : Fin N → Rat) :
    blockBilin G p_star d1 d2 X T u v =
      blockBilin G p_star d1 d2 (fun x => X x && A x) T u v +
      blockBilin G p_star d1 d2 (fun x => X x && !A x) T u v := by
  rw [blockBilin_eq_sum_row, blockBilin_eq_sum_row, blockBilin_eq_sum_row, ← sumFinRat_add]
  apply sumFinRat_congr; intro x
  cases X x <;> cases A x <;> simp <;> grind only

theorem blockBilin_split_right {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 d2 : Nat)
    (S Y B : Fin N → Bool) (u v : Fin N → Rat) :
    blockBilin G p_star d1 d2 S Y u v =
      blockBilin G p_star d1 d2 S (fun y => Y y && B y) u v +
      blockBilin G p_star d1 d2 S (fun y => Y y && !B y) u v := by
  rw [blockBilin_eq_sum_col, blockBilin_eq_sum_col, blockBilin_eq_sum_col, ← sumFinRat_add]
  apply sumFinRat_congr; intro y
  cases Y y <;> cases B y <;> simp <;> grind only

theorem normPow_split {N d : Nat} (hd : 1 ≤ d) {X : Fin N → Bool} {u : Fin N → Rat}
    (hu : IsProfile X d u) (A : Fin N → Bool) :
    normPow d u =
      normPow d (restrictProfile (fun x => X x && A x) u) +
      normPow d (restrictProfile (fun x => X x && !A x) u) := by
  rw [normPow_restrict_eq hd, normPow_restrict_eq hd, ← sumFinRat_add]
  unfold normPow
  apply sumFinRat_congr; intro x
  cases hXx : X x
  · simp [hu.2.1 x hXx, rat_zero_pow hd]; grind only
  · cases A x <;> simp <;> grind only

/-! ## Section 3: Uniform Potential Lower Bound (Eq. (6)) & Global Upper Bound -/

/-- **Equation (6) (`uniform_potential_lower`, Kim–Liu Section 5.1):**
    Uniform weights on non-empty `X, Y` with `bipRedDensity G X Y ≥ p_star` give
    `HasPotentialAtLeast G p_star d1 d2 X Y ((bipRedDensity G X Y - p_star)^(d1 * d2) * |X|^d2 * |Y|^d1)`. -/
theorem uniform_potential_lower {N : Nat} (G : SimpleGraph N) {p_star : Rat}
    {d1 d2 : Nat} (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    {X Y : Fin N → Bool} (hX : 1 ≤ maskCard X) (hY : 1 ≤ maskCard Y)
    (hdens : p_star ≤ bipRedDensity G X Y) :
    HasPotentialAtLeast G p_star d1 d2 X Y
      ((bipRedDensity G X Y - p_star) ^ (d1 * d2) *
        ((maskCard X : Nat) : Rat) ^ d2 * ((maskCard Y : Nat) : Rat) ^ d1) := by
  let u : Fin N → Rat := fun x => if X x then 1 else 0
  let v : Fin N → Rat := fun y => if Y y then 1 else 0
  have hX_pos : (0 : Rat) < ((maskCard X : Nat) : Rat) := by exact_mod_cast (by omega : 0 < maskCard X)
  have hY_pos : (0 : Rat) < ((maskCard Y : Nat) : Rat) := by exact_mod_cast (by omega : 0 < maskCard Y)
  have hX_ne : ((maskCard X : Nat) : Rat) ≠ 0 := by grind only
  have hY_ne : ((maskCard Y : Nat) : Rat) ≠ 0 := by grind only
  have hnorm_u : normPow d1 u = ((maskCard X : Nat) : Rat) := by
    rw [maskCard_toRat]; unfold normPow
    apply sumFinRat_congr; intro x
    dsimp only [u]; cases X x
    · simp [rat_zero_pow hd1]
    · simp [rat_one_pow]
  have hnorm_v : normPow d2 v = ((maskCard Y : Nat) : Rat) := by
    rw [maskCard_toRat]; unfold normPow
    apply sumFinRat_congr; intro y
    dsimp only [v]; cases Y y
    · simp [rat_zero_pow hd2]
    · simp [rat_one_pow]
  have hu_prof : IsProfile X d1 u := by
    refine ⟨fun x => by dsimp only [u]; split <;> grind only,
            fun x hx => by dsimp only [u]; simp [hx], ?_⟩
    rw [hnorm_u]; exact hX_pos
  have hv_prof : IsProfile Y d2 v := by
    refine ⟨fun y => by dsimp only [v]; split <;> grind only,
            fun y hy => by dsimp only [v]; simp [hy], ?_⟩
    rw [hnorm_v]; exact hY_pos
  have hbilin : blockBilin G p_star d1 d2 X Y u v =
      (((maskCard X : Nat) : Rat) * ((maskCard Y : Nat) : Rat)) * (bipRedDensity G X Y - p_star) := by
    unfold blockBilin bipRedDensity
    have hsum_split :
        sumFinRat N (fun x => sumFinRat N (fun y =>
          if X x && Y y then u x ^ (d1 - 1) * v y ^ (d2 - 1) * (chi G x y - p_star) else 0)) =
        sumFinRat N (fun x => sumFinRat N (fun y => if X x && Y y && G.adj x y then (1 : Rat) else 0)) -
        p_star * sumFinRat N (fun x => sumFinRat N (fun y => if X x && Y y then (1 : Rat) else 0)) := by
      rw [← sumFinRat_mul_left, ← sumFinRat_sub]
      apply sumFinRat_congr; intro x
      rw [← sumFinRat_mul_left, ← sumFinRat_sub]
      apply sumFinRat_congr; intro y
      dsimp only [u, v, chi]
      cases X x <;> cases Y y <;> cases G.adj x y <;> simp [rat_one_pow] <;> grind only
    rw [hsum_split]
    have hred_eq : sumFinRat N (fun x => sumFinRat N (fun y => if X x && Y y && G.adj x y then (1 : Rat) else 0)) =
        ((bipRedEdges G X Y : Nat) : Rat) := by
      unfold bipRedEdges
      rw [sumFinNat_toRat]
      apply sumFinRat_congr; intro x
      rw [sumFinNat_toRat]
      apply sumFinRat_congr; intro y
      cases (X x && Y y && G.adj x y) <;> exact_mod_cast rfl
    have hprod_eq : sumFinRat N (fun x => sumFinRat N (fun y => if X x && Y y then (1 : Rat) else 0)) =
        ((maskCard X : Nat) : Rat) * ((maskCard Y : Nat) : Rat) := by
      rw [maskCard_toRat X, maskCard_toRat Y, ← sumFinRat_mul_right]
      apply sumFinRat_congr; intro x
      rw [← sumFinRat_mul_left]
      apply sumFinRat_congr; intro y
      cases X x <;> cases Y y <;> simp <;> grind only
    rw [hred_eq, hprod_eq]
    have hcast_mul : (((maskCard X * maskCard Y : Nat) : Rat)) =
        ((maskCard X : Nat) : Rat) * ((maskCard Y : Nat) : Rat) := by exact_mod_cast rfl
    rw [hcast_mul]
    have hXY_ne : ((maskCard X : Nat) : Rat) * ((maskCard Y : Nat) : Rat) ≠ 0 :=
      by have := Rat.mul_pos hX_pos hY_pos; grind only
    grind only
  refine ⟨u, v, hu_prof, hv_prof, ?_⟩
  unfold xiVal
  rw [hbilin, hnorm_u, hnorm_v]
  have hXY_nn : 0 ≤ ((maskCard X : Nat) : Rat) * ((maskCard Y : Nat) : Rat) :=
    Rat.mul_nonneg (by grind only) (by grind only)
  have hdiff_nn : 0 ≤ bipRedDensity G X Y - p_star := by grind only
  rw [posPart_of_nonneg (Rat.mul_nonneg hXY_nn hdiff_nn),
      rat_mul_pow, rat_mul_pow ((maskCard X : Nat) : Rat) ((maskCard Y : Nat) : Rat)]
  have he1 := exp_split_d1 (d1 := d1) (d2 := d2) hd1
  have he2 := exp_split_d2 (d1 := d1) (d2 := d2) hd2
  have hXp : ((maskCard X : Nat) : Rat) ^ (d1 * d2) =
      ((maskCard X : Nat) : Rat) ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2 := by
    conv => lhs; rw [he1]
    exact rat_pow_add _ _ _
  have hYp : ((maskCard Y : Nat) : Rat) ^ (d1 * d2) =
      ((maskCard Y : Nat) : Rat) ^ (d1 * (d2 - 1)) * ((maskCard Y : Nat) : Rat) ^ d1 := by
    conv => lhs; rw [he2]
    exact rat_pow_add _ _ _
  rw [hXp, hYp]
  have hden_pos : 0 < ((maskCard X : Nat) : Rat) ^ (d2 * (d1 - 1)) *
      ((maskCard Y : Nat) : Rat) ^ (d1 * (d2 - 1)) :=
    Rat.mul_pos (rat_pow_pos hX_pos _) (rat_pow_pos hY_pos _)
  rw [rat_le_div_iff hden_pos]
  grind only

/-- Submask specialization of `holder_fin_rat` (`d ≥ 2`). -/
theorem holder_submask_rat {N d : Nat} (hd : 2 ≤ d) (S : Fin N → Bool)
    (u w : Fin N → Rat) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) :
    (sumFinRat N (fun i => if S i then u i ^ (d - 1) * w i else 0)) ^ d ≤
      normPow d (restrictProfile S u) ^ (d - 1) *
        sumFinRat N (fun i => if S i then w i ^ d else 0) := by
  have hh := holder_fin_rat hd (restrictProfile S u) (restrictProfile S w)
    (restrictProfile_nonneg S hu) (restrictProfile_nonneg S hw)
  have hlhs : sumFinRat N (fun i => restrictProfile S u i ^ (d - 1) * restrictProfile S w i) =
      sumFinRat N (fun i => if S i then u i ^ (d - 1) * w i else 0) := by
    apply sumFinRat_congr; intro i; unfold restrictProfile
    cases S i
    · simp [rat_zero_pow (by omega : 1 ≤ d - 1)]
    · simp
  have hrhs : sumFinRat N (fun i => restrictProfile S w i ^ d) =
      sumFinRat N (fun i => if S i then w i ^ d else 0) := by
    apply sumFinRat_congr; intro i; unfold restrictProfile
    cases S i
    · simp [rat_zero_pow (by omega : 1 ≤ d)]
    · simp
  unfold normPow
  rw [hlhs, hrhs] at hh
  exact hh

/-- Global upper bound `xiVal G p_star d1 d2 X Y u v ≤ |X|^d2 * |Y|^d1` (`0 < p_star`, `d1, d2 ≥ 2`). -/
theorem xiVal_upper_bound {N : Nat} (G : SimpleGraph N) {p_star : Rat} (hp0 : 0 < p_star)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2)
    (X Y : Fin N → Bool) {u v : Fin N → Rat}
    (hu : IsProfile X d1 u) (hv : IsProfile Y d2 v) :
    xiVal G p_star d1 d2 X Y u v ≤
      ((maskCard X : Nat) : Rat) ^ d2 * ((maskCard Y : Nat) : Rat) ^ d1 := by
  let Su := sumFinRat N (fun x => if X x then u x ^ (d1 - 1) else 0)
  let Sv := sumFinRat N (fun y => if Y y then v y ^ (d2 - 1) else 0)
  have hSu_nn : 0 ≤ Su := sumFinRat_nonneg (fun x => by
    split
    · exact rat_pow_nonneg (hu.1 x) _
    · grind only)
  have hSv_nn : 0 ≤ Sv := sumFinRat_nonneg (fun y => by
    split
    · exact rat_pow_nonneg (hv.1 y) _
    · grind only)
  have hbilin_le : blockBilin G p_star d1 d2 X Y u v ≤ Su * Sv := by
    have hprod : Su * Sv = sumFinRat N (fun x => sumFinRat N (fun y =>
        if X x && Y y then u x ^ (d1 - 1) * v y ^ (d2 - 1) else 0)) := by
      dsimp only [Su, Sv]
      rw [← sumFinRat_mul_right]
      apply sumFinRat_congr; intro x
      cases hXx : X x
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, Rat.zero_mul, sumFinRat_const]
        grind only
      · simp only [Bool.true_and, ↓reduceIte, ← sumFinRat_mul_left]
        apply sumFinRat_congr; intro y
        cases Y y <;> simp <;> grind only
    rw [hprod]; unfold blockBilin
    apply sumFinRat_le; intro x; apply sumFinRat_le; intro y
    cases (X x && Y y)
    · simp
    · simp only [↓reduceIte]
      have hchi : chi G x y - p_star ≤ 1 := by
        unfold chi; split <;> grind only
      have hnn := Rat.mul_nonneg (rat_pow_nonneg (hu.1 x) (d1 - 1)) (rat_pow_nonneg (hv.1 y) (d2 - 1))
      have hm := rat_mul_le_mul_left hchi hnn
      grind only
  have hpos_le : posPart (blockBilin G p_star d1 d2 X Y u v) ≤ Su * Sv := by
    have := posPart_mono hbilin_le
    rw [posPart_of_nonneg (Rat.mul_nonneg hSu_nn hSv_nn)] at this
    exact this
  have hhu : Su ^ d1 ≤ normPow d1 u ^ (d1 - 1) * ((maskCard X : Nat) : Rat) := by
    have hh := holder_submask_rat hd1 X u (fun _ => 1) hu.1 (fun _ => by grind only)
    have h1 : (fun i : Fin N => if X i then u i ^ (d1 - 1) * 1 else 0) =
        (fun i => if X i then u i ^ (d1 - 1) else 0) := by
      funext i; cases X i <;> simp <;> grind only
    have h2 : sumFinRat N (fun i => if X i then (1 : Rat) ^ d1 else 0) = ((maskCard X : Nat) : Rat) := by
      rw [maskCard_toRat]; apply sumFinRat_congr; intro i; cases X i <;> simp [rat_one_pow]
    have h3 : normPow d1 (restrictProfile X u) = normPow d1 u := by
      rw [normPow_restrict_eq (by omega)]; unfold normPow
      apply sumFinRat_congr; intro x
      cases hXx : X x
      · simp [hu.2.1 x hXx, rat_zero_pow (by omega : 1 ≤ d1)]
      · simp
    rw [h1, h2, h3] at hh
    exact hh
  have hhv : Sv ^ d2 ≤ normPow d2 v ^ (d2 - 1) * ((maskCard Y : Nat) : Rat) := by
    have hh := holder_submask_rat hd2 Y v (fun _ => 1) hv.1 (fun _ => by grind only)
    have h1 : (fun i : Fin N => if Y i then v i ^ (d2 - 1) * 1 else 0) =
        (fun i => if Y i then v i ^ (d2 - 1) else 0) := by
      funext i; cases Y i <;> simp <;> grind only
    have h2 : sumFinRat N (fun i => if Y i then (1 : Rat) ^ d2 else 0) = ((maskCard Y : Nat) : Rat) := by
      rw [maskCard_toRat]; apply sumFinRat_congr; intro i; cases Y i <;> simp [rat_one_pow]
    have h3 : normPow d2 (restrictProfile Y v) = normPow d2 v := by
      rw [normPow_restrict_eq (by omega)]; unfold normPow
      apply sumFinRat_congr; intro y
      cases hYy : Y y
      · simp [hv.2.1 y hYy, rat_zero_pow (by omega : 1 ≤ d2)]
      · simp
    rw [h1, h2, h3] at hh
    exact hh
  have hSu_pow : Su ^ (d1 * d2) ≤ normPow d1 u ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2 := by
    rw [rat_pow_mul Su d1 d2]
    have hp := rat_pow_le_pow (rat_pow_nonneg hSu_nn d1) hhu d2
    rw [rat_mul_pow, ← rat_pow_mul (normPow d1 u) (d1 - 1) d2, Nat.mul_comm (d1 - 1) d2] at hp
    exact hp
  have hSv_pow : Sv ^ (d1 * d2) ≤ normPow d2 v ^ (d1 * (d2 - 1)) * ((maskCard Y : Nat) : Rat) ^ d1 := by
    rw [Nat.mul_comm d1 d2, rat_pow_mul Sv d2 d1]
    have hp := rat_pow_le_pow (rat_pow_nonneg hSv_nn d2) hhv d1
    rw [rat_mul_pow, ← rat_pow_mul (normPow d2 v) (d2 - 1) d1, Nat.mul_comm (d2 - 1) d1] at hp
    exact hp
  unfold xiVal
  have hden_pos : 0 < normPow d1 u ^ (d2 * (d1 - 1)) * normPow d2 v ^ (d1 * (d2 - 1)) :=
    Rat.mul_pos (rat_pow_pos hu.2.2 _) (rat_pow_pos hv.2.2 _)
  rw [rat_div_le_iff hden_pos]
  have hp1 := rat_pow_le_pow (posPart_nonneg _) hpos_le (d1 * d2)
  rw [rat_mul_pow] at hp1
  have hX_nn : (0 : Rat) ≤ ((maskCard X : Nat) : Rat) ^ d2 :=
    rat_pow_nonneg (by exact_mod_cast Nat.zero_le _) d2
  have hY_nn : (0 : Rat) ≤ ((maskCard Y : Nat) : Rat) ^ d1 :=
    rat_pow_nonneg (by exact_mod_cast Nat.zero_le _) d1
  have hU_nn : 0 ≤ normPow d1 u := by have := hu.2.2; grind only
  have hV_nn : 0 ≤ normPow d2 v := by have := hv.2.2; grind only
  have hp2 := rat_mul_le_mul hSu_pow hSv_pow
    (rat_pow_nonneg hSu_nn _)
    (Rat.mul_nonneg (rat_pow_nonneg hV_nn _) hY_nn)
  have hcomm :
      (normPow d1 u ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2) *
      (normPow d2 v ^ (d1 * (d2 - 1)) * ((maskCard Y : Nat) : Rat) ^ d1) =
      (((maskCard X : Nat) : Rat) ^ d2 * ((maskCard Y : Nat) : Rat) ^ d1) *
      (normPow d1 u ^ (d2 * (d1 - 1)) * normPow d2 v ^ (d1 * (d2 - 1))) := by
    grind only
  rw [hcomm] at hp2
  exact Rat.le_trans hp1 hp2

/-! ## Section 4: One-Side Hölder Optimization (Eq. (8)) & Partition Subadditivity (Eq. (9)) -/

def optRowProfile {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d2 : Nat)
    (S T : Fin N → Bool) (v : Fin N → Rat) : Fin N → Rat :=
  fun x => if S x then posPart (rowScore G p_star d2 T v x) else 0

def optColProfile {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 : Nat)
    (S T : Fin N → Bool) (u : Fin N → Rat) : Fin N → Rat :=
  fun y => if T y then posPart (colScore G p_star d1 S u y) else 0

theorem optRowProfile_nonneg {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d2 : Nat)
    (S T : Fin N → Bool) (v : Fin N → Rat) (x : Fin N) :
    0 ≤ optRowProfile G p_star d2 S T v x := by
  unfold optRowProfile
  split
  · exact posPart_nonneg _
  · grind only

theorem optColProfile_nonneg {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d1 : Nat)
    (S T : Fin N → Bool) (u : Fin N → Rat) (y : Fin N) :
    0 ≤ optColProfile G p_star d1 S T u y := by
  unfold optColProfile
  split
  · exact posPart_nonneg _
  · grind only

theorem row_holder_bound {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1)
    (S T : Fin N → Bool) {u v : Fin N → Rat}
    (hu : IsProfile S d1 u) (hv : IsProfile T d2 v) :
    xiVal G p_star d1 d2 S T u v * normPow d2 v ^ (d1 * (d2 - 1)) ≤
      normPow d1 (optRowProfile G p_star d2 S T v) ^ d2 := by
  let u_opt := optRowProfile G p_star d2 S T v
  have hle_sum : posPart (blockBilin G p_star d1 d2 S T u v) ≤
      sumFinRat N (fun x => if S x then u x ^ (d1 - 1) * posPart (rowScore G p_star d2 T v x) else 0) := by
    have h1 : blockBilin G p_star d1 d2 S T u v ≤
        sumFinRat N (fun x => if S x then u x ^ (d1 - 1) * posPart (rowScore G p_star d2 T v x) else 0) := by
      rw [blockBilin_eq_sum_row]
      apply sumFinRat_le; intro x
      cases S x
      · simp
      · simp only [↓reduceIte]
        exact rat_mul_le_mul_left (le_posPart _) (rat_pow_nonneg (hu.1 x) _)
    have hrhs_nn : 0 ≤ sumFinRat N (fun x =>
        if S x then u x ^ (d1 - 1) * posPart (rowScore G p_star d2 T v x) else 0) :=
      sumFinRat_nonneg (fun x => by
        split
        · exact Rat.mul_nonneg (rat_pow_nonneg (hu.1 x) _) (posPart_nonneg _)
        · grind only)
    have hp := posPart_mono h1
    rw [posPart_of_nonneg hrhs_nn] at hp
    exact hp
  have hh := holder_submask_rat hd1 S u (fun x => posPart (rowScore G p_star d2 T v x))
    hu.1 (fun _ => posPart_nonneg _)
  have hnorm_S : normPow d1 (restrictProfile S u) = normPow d1 u := by
    rw [normPow_restrict_eq (by omega)]; unfold normPow
    apply sumFinRat_congr; intro x
    cases hSx : S x
    · simp [hu.2.1 x hSx, rat_zero_pow (by omega : 1 ≤ d1)]
    · simp
  have huopt_norm : sumFinRat N (fun x => if S x then posPart (rowScore G p_star d2 T v x) ^ d1 else 0) =
      normPow d1 u_opt := by
    dsimp only [u_opt]; unfold normPow optRowProfile
    apply sumFinRat_congr; intro x
    cases S x
    · simp [rat_zero_pow (by omega : 1 ≤ d1)]
    · simp
  rw [hnorm_S, huopt_norm] at hh
  have hp_d1 := Rat.le_trans (rat_pow_le_pow (posPart_nonneg _) hle_sum d1) hh
  have hp_d2 := rat_pow_le_pow (rat_pow_nonneg (posPart_nonneg _) d1) hp_d1 d2
  rw [← rat_pow_mul, rat_mul_pow, ← rat_pow_mul (normPow d1 u) (d1 - 1) d2,
      Nat.mul_comm (d1 - 1) d2] at hp_d2
  unfold xiVal
  have hU_pos : 0 < normPow d1 u ^ (d2 * (d1 - 1)) := rat_pow_pos hu.2.2 _
  have hV_pos : 0 < normPow d2 v ^ (d1 * (d2 - 1)) := rat_pow_pos hv.2.2 _
  have hU_ne : normPow d1 u ^ (d2 * (d1 - 1)) ≠ 0 := by grind only
  have hV_ne : normPow d2 v ^ (d1 * (d2 - 1)) ≠ 0 := by grind only
  have hsimp : (posPart (blockBilin G p_star d1 d2 S T u v) ^ (d1 * d2) /
      (normPow d1 u ^ (d2 * (d1 - 1)) * normPow d2 v ^ (d1 * (d2 - 1)))) *
      normPow d2 v ^ (d1 * (d2 - 1)) =
      posPart (blockBilin G p_star d1 d2 S T u v) ^ (d1 * d2) /
      normPow d1 u ^ (d2 * (d1 - 1)) := by
    grind only
  rw [hsimp, rat_div_le_iff hU_pos, Rat.mul_comm]
  exact hp_d2

theorem optRowProfile_xiVal_eq {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1)
    (S T : Fin N → Bool) {v : Fin N → Rat} (hv : IsProfile T d2 v)
    (hpos : 0 < normPow d1 (optRowProfile G p_star d2 S T v)) :
    IsProfile S d1 (optRowProfile G p_star d2 S T v) ∧
    xiVal G p_star d1 d2 S T (optRowProfile G p_star d2 S T v) v *
      normPow d2 v ^ (d1 * (d2 - 1)) =
      normPow d1 (optRowProfile G p_star d2 S T v) ^ d2 := by
  let u_opt := optRowProfile G p_star d2 S T v
  have hu_prof : IsProfile S d1 u_opt :=
    ⟨optRowProfile_nonneg G p_star d2 S T v,
     fun x hx => by dsimp only [u_opt]; unfold optRowProfile; simp [hx],
     hpos⟩
  refine ⟨hu_prof, ?_⟩
  have hbilin : blockBilin G p_star d1 d2 S T u_opt v = normPow d1 u_opt := by
    rw [blockBilin_eq_sum_row]
    dsimp only [u_opt]; unfold normPow optRowProfile
    apply sumFinRat_congr; intro x
    cases S x
    · simp [rat_zero_pow (by omega : 1 ≤ d1)]
    · simp [posPart_pow_mul_self hd1]
  unfold xiVal
  change (posPart (blockBilin G p_star d1 d2 S T u_opt v) ^ (d1 * d2) /
      (normPow d1 u_opt ^ (d2 * (d1 - 1)) * normPow d2 v ^ (d1 * (d2 - 1)))) *
      normPow d2 v ^ (d1 * (d2 - 1)) = normPow d1 u_opt ^ d2
  have hU_nn : 0 ≤ normPow d1 u_opt := by grind only
  rw [hbilin, posPart_of_nonneg hU_nn]
  have he1 := exp_split_d1 (d1 := d1) (d2 := d2) (by omega)
  have hUp : normPow d1 u_opt ^ (d1 * d2) =
      normPow d1 u_opt ^ (d2 * (d1 - 1)) * normPow d1 u_opt ^ d2 := by
    conv => lhs; rw [he1]
    exact rat_pow_add _ _ _
  rw [hUp]
  have hU_ne : normPow d1 u_opt ^ (d2 * (d1 - 1)) ≠ 0 :=
    by have := rat_pow_pos hpos (d2 * (d1 - 1)); grind only
  have hV_ne : normPow d2 v ^ (d1 * (d2 - 1)) ≠ 0 :=
    by have := rat_pow_pos hv.2.2 (d1 * (d2 - 1)); grind only
  grind only

theorem col_holder_bound {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd2 : 2 ≤ d2)
    (S T : Fin N → Bool) {u v : Fin N → Rat}
    (hu : IsProfile S d1 u) (hv : IsProfile T d2 v) :
    xiVal G p_star d1 d2 S T u v * normPow d1 u ^ (d2 * (d1 - 1)) ≤
      normPow d2 (optColProfile G p_star d1 S T u) ^ d1 := by
  let v_opt := optColProfile G p_star d1 S T u
  have hle_sum : posPart (blockBilin G p_star d1 d2 S T u v) ≤
      sumFinRat N (fun y => if T y then v y ^ (d2 - 1) * posPart (colScore G p_star d1 S u y) else 0) := by
    have h1 : blockBilin G p_star d1 d2 S T u v ≤
        sumFinRat N (fun y => if T y then v y ^ (d2 - 1) * posPart (colScore G p_star d1 S u y) else 0) := by
      rw [blockBilin_eq_sum_col]
      apply sumFinRat_le; intro y
      cases T y
      · simp
      · simp only [↓reduceIte]
        exact rat_mul_le_mul_left (le_posPart _) (rat_pow_nonneg (hv.1 y) _)
    have hrhs_nn : 0 ≤ sumFinRat N (fun y =>
        if T y then v y ^ (d2 - 1) * posPart (colScore G p_star d1 S u y) else 0) :=
      sumFinRat_nonneg (fun y => by
        split
        · exact Rat.mul_nonneg (rat_pow_nonneg (hv.1 y) _) (posPart_nonneg _)
        · grind only)
    have hp := posPart_mono h1
    rw [posPart_of_nonneg hrhs_nn] at hp
    exact hp
  have hh := holder_submask_rat hd2 T v (fun y => posPart (colScore G p_star d1 S u y))
    hv.1 (fun _ => posPart_nonneg _)
  have hnorm_T : normPow d2 (restrictProfile T v) = normPow d2 v := by
    rw [normPow_restrict_eq (by omega)]; unfold normPow
    apply sumFinRat_congr; intro y
    cases hTy : T y
    · simp [hv.2.1 y hTy, rat_zero_pow (by omega : 1 ≤ d2)]
    · simp
  have hvopt_norm : sumFinRat N (fun y => if T y then posPart (colScore G p_star d1 S u y) ^ d2 else 0) =
      normPow d2 v_opt := by
    dsimp only [v_opt]; unfold normPow optColProfile
    apply sumFinRat_congr; intro y
    cases T y
    · simp [rat_zero_pow (by omega : 1 ≤ d2)]
    · simp
  rw [hnorm_T, hvopt_norm] at hh
  have hp_d2 := Rat.le_trans (rat_pow_le_pow (posPart_nonneg _) hle_sum d2) hh
  have hp_d1 := rat_pow_le_pow (rat_pow_nonneg (posPart_nonneg _) d2) hp_d2 d1
  rw [← rat_pow_mul, Nat.mul_comm d2 d1, rat_mul_pow,
      ← rat_pow_mul (normPow d2 v) (d2 - 1) d1, Nat.mul_comm (d2 - 1) d1] at hp_d1
  unfold xiVal
  have hU_pos : 0 < normPow d1 u ^ (d2 * (d1 - 1)) := rat_pow_pos hu.2.2 _
  have hV_pos : 0 < normPow d2 v ^ (d1 * (d2 - 1)) := rat_pow_pos hv.2.2 _
  have hU_ne : normPow d1 u ^ (d2 * (d1 - 1)) ≠ 0 := by grind only
  have hV_ne : normPow d2 v ^ (d1 * (d2 - 1)) ≠ 0 := by grind only
  have hsimp : (posPart (blockBilin G p_star d1 d2 S T u v) ^ (d1 * d2) /
      (normPow d1 u ^ (d2 * (d1 - 1)) * normPow d2 v ^ (d1 * (d2 - 1)))) *
      normPow d1 u ^ (d2 * (d1 - 1)) =
      posPart (blockBilin G p_star d1 d2 S T u v) ^ (d1 * d2) /
      normPow d2 v ^ (d1 * (d2 - 1)) := by
    grind only
  rw [hsimp, rat_div_le_iff hV_pos, Rat.mul_comm]
  exact hp_d1

/-- Exact column stationarity of `optColProfile`: for every `T'`, `SubMask T' T`,
    `blockBilin G p_star d1 d2 S T' u (optColProfile G p_star d1 S T u) =
     normPow d2 (restrictProfile T' (optColProfile G p_star d1 S T u))`. -/
theorem optColProfile_exact_balance {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    (d1 : Nat) {d2 : Nat} (hd2 : 2 ≤ d2)
    (S T T' : Fin N → Bool) (hsub : SubMask T' T) (u : Fin N → Rat) :
    blockBilin G p_star d1 d2 S T' u (optColProfile G p_star d1 S T u) =
      normPow d2 (restrictProfile T' (optColProfile G p_star d1 S T u)) := by
  rw [blockBilin_eq_sum_col, normPow_restrict_eq (by omega)]
  unfold optColProfile
  apply sumFinRat_congr; intro y
  cases hT'y : T' y
  · simp
  · simp [hsub y hT'y, posPart_pow_mul_self hd2]

theorem optColProfile_xiVal_eq {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd2 : 2 ≤ d2)
    (S T : Fin N → Bool) {u : Fin N → Rat} (hu : IsProfile S d1 u)
    (hpos : 0 < normPow d2 (optColProfile G p_star d1 S T u)) :
    IsProfile T d2 (optColProfile G p_star d1 S T u) ∧
    xiVal G p_star d1 d2 S T u (optColProfile G p_star d1 S T u) *
      normPow d1 u ^ (d2 * (d1 - 1)) =
      normPow d2 (optColProfile G p_star d1 S T u) ^ d1 := by
  let v_opt := optColProfile G p_star d1 S T u
  have hv_prof : IsProfile T d2 v_opt :=
    ⟨optColProfile_nonneg G p_star d1 S T u,
     fun y hy => by dsimp only [v_opt]; unfold optColProfile; simp [hy],
     hpos⟩
  refine ⟨hv_prof, ?_⟩
  have hbilin : blockBilin G p_star d1 d2 S T u v_opt = normPow d2 v_opt := by
    have hb := optColProfile_exact_balance G p_star d1 hd2 S T T (fun _ h => h) u
    have hrest : normPow d2 (restrictProfile T v_opt) = normPow d2 v_opt := by
      rw [normPow_restrict_eq (by omega)]; unfold normPow
      apply sumFinRat_congr; intro y
      cases hTy : T y
      · simp [hv_prof.2.1 y hTy, rat_zero_pow (by omega : 1 ≤ d2)]
      · simp
    rw [hrest] at hb; exact hb
  unfold xiVal
  change (posPart (blockBilin G p_star d1 d2 S T u v_opt) ^ (d1 * d2) /
      (normPow d1 u ^ (d2 * (d1 - 1)) * normPow d2 v_opt ^ (d1 * (d2 - 1)))) *
      normPow d1 u ^ (d2 * (d1 - 1)) = normPow d2 v_opt ^ d1
  have hV_nn : 0 ≤ normPow d2 v_opt := by grind only
  rw [hbilin, posPart_of_nonneg hV_nn]
  have he2 := exp_split_d2 (d1 := d1) (d2 := d2) (by omega)
  have hVp : normPow d2 v_opt ^ (d1 * d2) =
      normPow d2 v_opt ^ (d1 * (d2 - 1)) * normPow d2 v_opt ^ d1 := by
    conv => lhs; rw [he2]
    exact rat_pow_add _ _ _
  rw [hVp]
  have hU_ne : normPow d1 u ^ (d2 * (d1 - 1)) ≠ 0 :=
    by have := rat_pow_pos hu.2.2 (d2 * (d1 - 1)); grind only
  have hV_ne : normPow d2 v_opt ^ (d1 * (d2 - 1)) ≠ 0 :=
    by have := rat_pow_pos hpos (d1 * (d2 - 1)); grind only
  grind only

/-- **Multicolor Partition Subadditivity (`partition_subadditivity_multicolor`, Eq. (9) + Eq. (18)):**
    If `X_part : Fin m → Fin N → Bool` partitions `S`, `h_i > 0` with `∑_i h_i ≤ μ`,
    and `HasPotentialAtLeast G p_star d1 d2 S T (μ ^ d2 * target)` (`target > 0`),
    then some `i : Fin m` satisfies `HasPotentialAtLeast G p_star d1 d2 (X_part i) T (h_i ^ d2 * target)`. -/
theorem partition_subadditivity_multicolor {N m : Nat} (hm : 1 ≤ m)
    (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2)
    (S T : Fin N → Bool) (X_part : Fin m → Fin N → Bool)
    (hsub : ∀ i : Fin m, SubMask (X_part i) S)
    (hdisj : ∀ (i j : Fin m) (x : Fin N), X_part i x = true → X_part j x = true → i = j)
    (hcov : ∀ x : Fin N, S x = true → ∃ i : Fin m, X_part i x = true)
    {h : Fin m → Rat} {μ target : Rat}
    (hh : ∀ i, 0 < h i) (hμ : 0 < μ) (htarget : 0 < target)
    (hsum_h : sumFinRat m h ≤ μ)
    (hpot : HasPotentialAtLeast G p_star d1 d2 S T (μ ^ d2 * target)) :
    ∃ i : Fin m, HasPotentialAtLeast G p_star d1 d2 (X_part i) T (h i ^ d2 * target) := by
  obtain ⟨u, v, hu, hv, hxi⟩ := hpot
  let A : Fin m → Rat := fun i => normPow d1 (optRowProfile G p_star d2 (X_part i) T v)
  have hA_nn : ∀ i, 0 ≤ A i := fun i => normPow_nonneg (optRowProfile_nonneg G p_star d2 (X_part i) T v)
  have hA_sum : sumFinRat m A = normPow d1 (optRowProfile G p_star d2 S T v) := by
    dsimp only [A]; unfold normPow optRowProfile
    rw [sumFinRat_swap]
    apply sumFinRat_congr; intro x
    cases hSx : S x
    · have h0 : (fun i : Fin m =>
          (if X_part i x then posPart (rowScore G p_star d2 T v x) else 0) ^ d1) = fun _ => 0 := by
        funext i
        cases hix : X_part i x
        · simp [rat_zero_pow (by omega : 1 ≤ d1)]
        · have := hsub i x hix; rw [hSx] at this; contradiction
      rw [h0, sumFinRat_const]
      simp [rat_zero_pow (by omega : 1 ≤ d1)]
    · obtain ⟨i0, hi0⟩ := hcov x hSx
      simp only [↓reduceIte]
      have hrew : (fun i : Fin m =>
          (if X_part i x then posPart (rowScore G p_star d2 T v x) else 0) ^ d1) =
          (fun i : Fin m => if i = i0 then posPart (rowScore G p_star d2 T v x) ^ d1 else 0) := by
        funext i
        by_cases hi : i = i0
        · subst hi; simp [hi0]
        · cases hix : X_part i x
          · simp [hi, rat_zero_pow (by omega : 1 ≤ d1)]
          · exfalso; exact hi (hdisj i i0 x hix hi0)
      rw [hrew, sumFinRat_single]
  let V_fac := normPow d2 v ^ (d1 * (d2 - 1))
  have hV_pos : 0 < V_fac := rat_pow_pos hv.2.2 _
  let Z := target * V_fac
  have hZ_pos : 0 < Z := Rat.mul_pos htarget hV_pos
  have htot : μ ^ d2 * Z ≤ (sumFinRat m A) ^ d2 := by
    rw [hA_sum]
    have hrow := row_holder_bound G p_star hd1 S T hu hv
    have hm1 := rat_mul_le_mul_right hxi (by grind only : 0 ≤ V_fac)
    dsimp only [Z]
    have hassoc : (μ ^ d2 * target) * V_fac = μ ^ d2 * (target * V_fac) := by grind only
    rw [← hassoc]
    exact Rat.le_trans hm1 hrow
  obtain ⟨i_win, hwin⟩ := multicolor_partition_pigeonhole hm (by omega : 1 ≤ d2)
    hA_nn hh hμ (by grind only) hsum_h htot
  have hAi_pos : 0 < A i_win := by
    have hhi_pos : 0 < h i_win ^ d2 * Z := Rat.mul_pos (rat_pow_pos (hh i_win) d2) hZ_pos
    have hpow_pos : 0 < A i_win ^ d2 := by grind only
    exact Classical.byContradiction fun hnot => by
      have : A i_win = 0 := by have := hA_nn i_win; grind only
      rw [this, rat_zero_pow (by omega)] at hpow_pos
      grind only
  obtain ⟨hu_i, heq_i⟩ := optRowProfile_xiVal_eq G p_star hd1 (X_part i_win) T hv hAi_pos
  refine ⟨i_win, optRowProfile G p_star d2 (X_part i_win) T v, v, hu_i, hv, ?_⟩
  apply rat_le_of_mul_le_mul_right hV_pos
  rw [heq_i]
  have hassoc : (h i_win ^ d2 * target) * V_fac = h i_win ^ d2 * Z := by dsimp only [Z]; grind only
  rw [hassoc]; exact hwin

/-- **Pivot-Deletion Red Upper Bound (`pivot_deletion_red_upper`, Eq. (9) + Eq. (10)):**
    When Red fails on `(X_R, Y_R)` (`¬ HasPotentialAtLeast ... (lam ^ d1 * Phi)`),
    adding the single pivot `v_piv` (`S_red = X_R ⊔ {v_piv}`) keeps
    `xiVal G p_star d1 d2 S_red Y_R u_S v_R ≤ (r_lam + epsPiv) ^ d2 * Phi`. -/
theorem pivot_deletion_red_upper {N : Nat} (G : SimpleGraph N) {p_star : Rat}
    (_hp0 : 0 < p_star) (hp1 : p_star < 1)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2)
    {Y Y_R S_red X_R : Fin N → Bool} {v_piv : Fin N}
    (hYR_sub : SubMask Y_R Y)
    (hS_split : ∀ x : Fin N, S_red x = true ↔ (x = v_piv ∨ X_R x = true))
    (hXR_not_piv : X_R v_piv = false)
    (hjoin_YR : ∀ y : Fin N, Y_R y = true → G.adj v_piv y = true)
    {lam r_lam eps_piv Phi : Rat}
    (_hlam0 : 0 < lam) (hrlam0 : 0 < r_lam) (heps0 : 0 < eps_piv)
    (hlam_r : lam ^ d1 ≤ r_lam ^ d2)
    (hpiv_eps : (1 - p_star) ^ d1 ≤ eps_piv)
    (hPhi_Y : ((maskCard Y : Nat) : Rat) ^ d1 ≤ Phi)
    (hRedFail : ¬ HasPotentialAtLeast G p_star d1 d2 X_R Y_R (lam ^ d1 * Phi))
    {u_S v_R : Fin N → Rat} (huS : IsProfile S_red d1 u_S) (hvR : IsProfile Y_R d2 v_R) :
    xiVal G p_star d1 d2 S_red Y_R u_S v_R ≤ (r_lam + eps_piv) ^ d2 * Phi := by
  have hrow := row_holder_bound G p_star hd1 S_red Y_R huS hvR
  let A_XR := normPow d1 (optRowProfile G p_star d2 X_R Y_R v_R)
  let A_piv := posPart (rowScore G p_star d2 Y_R v_R v_piv) ^ d1
  have hAXR_nn : 0 ≤ A_XR := normPow_nonneg (optRowProfile_nonneg G p_star d2 X_R Y_R v_R)
  have hApiv_nn : 0 ≤ A_piv := rat_pow_nonneg (posPart_nonneg _) d1
  have hsum_A : normPow d1 (optRowProfile G p_star d2 S_red Y_R v_R) = A_XR + A_piv := by
    dsimp only [A_XR, A_piv]
    have hsingle : posPart (rowScore G p_star d2 Y_R v_R v_piv) ^ d1 =
        sumFinRat N (fun x => if x = v_piv then posPart (rowScore G p_star d2 Y_R v_R v_piv) ^ d1 else 0) :=
      (sumFinRat_single N v_piv _).symm
    rw [hsingle]; unfold normPow optRowProfile
    rw [← sumFinRat_add]
    apply sumFinRat_congr; intro x
    by_cases hxp : x = v_piv
    · subst hxp
      have hSp : S_red x = true := (hS_split x).mpr (Or.inl rfl)
      simp [hSp, hXR_not_piv, rat_zero_pow (by omega : 1 ≤ d1)]; grind only
    · simp only [hxp, ↓reduceIte]
      cases hSx : S_red x
      · have hXRx : X_R x = false := by
          cases h1 : X_R x
          · rfl
          · have := (hS_split x).mpr (Or.inr h1); rw [hSx] at this; contradiction
        simp [hXRx, rat_zero_pow (by omega : 1 ≤ d1)]; grind only
      · have hor := (hS_split x).mp hSx
        cases hor with
        | inl h => exact absurd h hxp
        | inr hXRx => simp [hXRx]; grind only
  let V_fac := normPow d2 v_R ^ (d1 * (d2 - 1))
  have hV_pos : 0 < V_fac := rat_pow_pos hvR.2.2 _
  have hPhi_nn : 0 ≤ Phi :=
    Rat.le_trans (rat_pow_nonneg (by exact_mod_cast Nat.zero_le (maskCard Y)) d1) hPhi_Y
  let Z_R := Phi * V_fac
  have hZR_nn : 0 ≤ Z_R := Rat.mul_nonneg hPhi_nn (by grind only)
  -- Bound 1: `A_XR ^ d2 ≤ r_lam ^ d2 * Z_R` from `hRedFail`:
  have h1_bound : A_XR ^ d2 ≤ r_lam ^ d2 * Z_R := by
    by_cases hA0 : A_XR = 0
    · rw [hA0, rat_zero_pow (by omega : 1 ≤ d2)]
      exact Rat.mul_nonneg (rat_pow_nonneg (by grind only) d2) hZR_nn
    · have hA_pos : 0 < A_XR := by grind only
      obtain ⟨hu_XR, heq_XR⟩ := optRowProfile_xiVal_eq G p_star hd1 X_R Y_R hvR hA_pos
      have hlt_lam : xiVal G p_star d1 d2 X_R Y_R (optRowProfile G p_star d2 X_R Y_R v_R) v_R <
          lam ^ d1 * Phi :=
        Classical.byContradiction fun hge =>
          hRedFail ⟨_, v_R, hu_XR, hvR, by grind only⟩
      have hm1 := rat_mul_lt_mul_right hlt_lam hV_pos
      rw [heq_XR] at hm1
      have hm2 : (lam ^ d1 * Phi) * V_fac ≤ r_lam ^ d2 * Z_R := by
        dsimp only [Z_R]
        have hassoc : (lam ^ d1 * Phi) * V_fac = lam ^ d1 * (Phi * V_fac) := by grind only
        rw [hassoc]
        exact rat_mul_le_mul_right hlam_r hZR_nn
      grind only
  -- Bound 2: `A_piv ^ d2 ≤ eps_piv ^ d2 * Z_R` from singleton potential (Eq. (10)):
  have h2_bound : A_piv ^ d2 ≤ eps_piv ^ d2 * Z_R := by
    have hscore_eq : rowScore G p_star d2 Y_R v_R v_piv =
        (1 - p_star) * sumFinRat N (fun y => if Y_R y then v_R y ^ (d2 - 1) else 0) := by
      unfold rowScore
      rw [← sumFinRat_mul_left]
      apply sumFinRat_congr; intro y
      cases hYRy : Y_R y
      · simp
      · simp only [↓reduceIte]
        unfold chi
        simp [hjoin_YR y hYRy]; grind only
    let Sv := sumFinRat N (fun y => if Y_R y then v_R y ^ (d2 - 1) else 0)
    have hSv_nn : 0 ≤ Sv := sumFinRat_nonneg (fun y => by
      split
      · exact rat_pow_nonneg (hvR.1 y) _
      · grind only)
    have h1mp_nn : 0 ≤ 1 - p_star := by grind only
    have hApiv_eq : A_piv = (1 - p_star) ^ d1 * Sv ^ d1 := by
      dsimp only [A_piv]
      rw [hscore_eq, posPart_of_nonneg (Rat.mul_nonneg h1mp_nn hSv_nn), rat_mul_pow]
    have hh := holder_submask_rat hd2 Y_R v_R (fun _ => 1) hvR.1 (fun _ => by grind only)
    have h1 : (fun i : Fin N => if Y_R i then v_R i ^ (d2 - 1) * 1 else 0) =
        (fun i => if Y_R i then v_R i ^ (d2 - 1) else 0) := by
      funext i; cases Y_R i <;> simp <;> grind only
    have h2 : sumFinRat N (fun i => if Y_R i then (1 : Rat) ^ d2 else 0) = ((maskCard Y_R : Nat) : Rat) := by
      rw [maskCard_toRat]; apply sumFinRat_congr; intro i; cases Y_R i <;> simp [rat_one_pow]
    have h3 : normPow d2 (restrictProfile Y_R v_R) = normPow d2 v_R := by
      rw [normPow_restrict_eq (by omega)]; unfold normPow
      apply sumFinRat_congr; intro y
      cases hYRy : Y_R y
      · simp [hvR.2.1 y hYRy, rat_zero_pow (by omega : 1 ≤ d2)]
      · simp
    rw [h1, h2, h3] at hh
    have hSv_d1d2 : (Sv ^ d1) ^ d2 ≤ V_fac * ((maskCard Y_R : Nat) : Rat) ^ d1 := by
      rw [← rat_pow_mul Sv d1 d2, Nat.mul_comm d1 d2, rat_pow_mul Sv d2 d1]
      have hp := rat_pow_le_pow (rat_pow_nonneg hSv_nn d2) hh d1
      rw [rat_mul_pow, ← rat_pow_mul (normPow d2 v_R) (d2 - 1) d1, Nat.mul_comm (d2 - 1) d1] at hp
      exact hp
    have hYR_le_Phi : ((maskCard Y_R : Nat) : Rat) ^ d1 ≤ Phi := by
      have hm_nat : maskCard Y_R ≤ maskCard Y := maskCard_mono hYR_sub
      have hm_rat : ((maskCard Y_R : Nat) : Rat) ≤ ((maskCard Y : Nat) : Rat) := by exact_mod_cast hm_nat
      exact Rat.le_trans (rat_pow_le_pow (by exact_mod_cast Nat.zero_le _) hm_rat d1) hPhi_Y
    have hSv_Z : (Sv ^ d1) ^ d2 ≤ Z_R := by
      have hm := rat_mul_le_mul_left hYR_le_Phi (by grind only : 0 ≤ V_fac)
      dsimp only [Z_R]
      have hcomm : V_fac * Phi = Phi * V_fac := by grind only
      rw [← hcomm]
      exact Rat.le_trans hSv_d1d2 hm
    rw [hApiv_eq, rat_mul_pow]
    have hp_eps : ((1 - p_star) ^ d1) ^ d2 ≤ eps_piv ^ d2 :=
      rat_pow_le_pow (rat_pow_nonneg h1mp_nn d1) hpiv_eps d2
    exact rat_mul_le_mul hp_eps hSv_Z
      (rat_pow_nonneg (rat_pow_nonneg h1mp_nn d1) d2) hZR_nn
  have hcomb := pow_add_bound_of_pow_le (d := d2) (by omega)
    hAXR_nn hApiv_nn hrlam0 heps0 h1_bound h2_bound
  rw [← hsum_A] at hcomb
  have htot := Rat.le_trans hrow hcomb
  apply rat_le_of_mul_le_mul_right hV_pos
  have hassoc : ((r_lam + eps_piv) ^ d2 * Phi) * V_fac = (r_lam + eps_piv) ^ d2 * Z_R := by
    dsimp only [Z_R]; grind only
  rw [hassoc]; exact htot

/-! ## Section 5: Claim 5.2 (`(M1)` Quantitative Sinkhorn, `(M2)` Dense Pivot, `(M3)` Reweighting) -/

/-- Pinsker / quadratic-Bernoulli gain for one row-optimization step when `c ≥ a + ε0` (`0 < a < 1`). -/
theorem pinsker_holder_gain {d1 : Nat} (hd1 : 2 ≤ d1) {a c ε0 : Rat}
    (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 < ε0) (_hε1 : ε0 ≤ 1) (hgap : a + ε0 ≤ c) :
    1 + ε0 * ε0 ≤ c ^ d1 / a ^ (d1 - 1) +
      (if c < 1 then (1 - c) ^ d1 / (1 - a) ^ (d1 - 1) else 0) := by
  have ha_ne : a ≠ 0 := by grind only
  have hap_pos : 0 < a ^ (d1 - 1) := rat_pow_pos ha0 (d1 - 1)
  have hap_ne : a ^ (d1 - 1) ≠ 0 := by grind only
  have hc_pos : 0 < c := by grind only
  let x1 := (c - a) / a
  have hx1 : 1 + x1 = c / a := by dsimp only [x1]; grind only
  have hx1_nn : 0 ≤ 1 + x1 := by rw [hx1]; exact rat_div_nonneg (by grind only) ha0
  have hb1 := bernoulli_quad_rat hx1_nn hd1
  rw [hx1, rat_div_pow c a ha_ne d1] at hb1
  have hm1 := rat_mul_le_mul_left hb1 (by grind only : 0 ≤ a)
  have hrhs1 : a * (c ^ d1 / a ^ d1) = c ^ d1 / a ^ (d1 - 1) := by
    have hd1_eq : d1 = (d1 - 1) + 1 := by omega
    have hap : a ^ d1 = a ^ (d1 - 1) * a := by
      conv => lhs; rw [hd1_eq]
      rw [Rat.pow_succ]
    rw [hap]; grind only
  have hlhs1 : a * (1 + (d1 : Rat) * x1 + x1 * x1) =
      a + (d1 : Rat) * (c - a) + ((c - a) * (c - a)) / a := by
    dsimp only [x1]; grind only
  rw [hrhs1, hlhs1] at hm1
  have hsq_ge : ε0 * ε0 ≤ ((c - a) * (c - a)) / a := by
    have hdiff_nn : 0 ≤ c - a := by grind only
    have hε_nn : 0 ≤ ε0 := by grind only
    have hsq1 : ε0 * ε0 ≤ (c - a) * (c - a) :=
      rat_mul_le_mul (by grind only) (by grind only) hε_nn hdiff_nn
    have hsq2 : (c - a) * (c - a) ≤ ((c - a) * (c - a)) / a := by
      rw [rat_le_div_iff ha0]
      have hca2_nn : 0 ≤ (c - a) * (c - a) := rat_sq_nonneg (c - a)
      have hm := rat_mul_le_mul_left (by grind only : a ≤ 1) hca2_nn
      grind only
    exact Rat.le_trans hsq1 hsq2
  by_cases hc1 : c < 1
  · simp only [hc1, ↓reduceIte]
    have h1ma_pos : 0 < 1 - a := by grind only
    have h1ma_ne : 1 - a ≠ 0 := by grind only
    have h1map_ne : (1 - a) ^ (d1 - 1) ≠ 0 := by
      have := rat_pow_pos h1ma_pos (d1 - 1)
      grind only
    let x2 := (a - c) / (1 - a)
    have hx2 : 1 + x2 = (1 - c) / (1 - a) := by dsimp only [x2]; grind only
    have hx2_nn : 0 ≤ 1 + x2 := by rw [hx2]; exact rat_div_nonneg (by grind only) h1ma_pos
    have hb2 := bernoulli_quad_rat hx2_nn hd1
    rw [hx2, rat_div_pow (1 - c) (1 - a) h1ma_ne d1] at hb2
    have hm2 := rat_mul_le_mul_left hb2 (by grind only : 0 ≤ 1 - a)
    have hrhs2 : (1 - a) * ((1 - c) ^ d1 / (1 - a) ^ d1) = (1 - c) ^ d1 / (1 - a) ^ (d1 - 1) := by
      have hd1_eq : d1 = (d1 - 1) + 1 := by omega
      have hap : (1 - a) ^ d1 = (1 - a) ^ (d1 - 1) * (1 - a) := by
        conv => lhs; rw [hd1_eq]
        rw [Rat.pow_succ]
      rw [hap]; grind only
    have hlhs2 : (1 - a) * (1 + (d1 : Rat) * x2 + x2 * x2) =
        (1 - a) + (d1 : Rat) * (a - c) + (1 - a) * (x2 * x2) := by
      dsimp only [x2]; grind only
    rw [hrhs2, hlhs2] at hm2
    have hx2_sq_nn : 0 ≤ (1 - a) * (x2 * x2) := Rat.mul_nonneg (by grind only) (rat_sq_nonneg x2)
    grind only
  · simp only [hc1, ↓reduceIte]
    have hc_ge1 : 1 ≤ c := by grind only
    have hd1_ge2 : (2 : Rat) ≤ (d1 : Rat) := by exact_mod_cast hd1
    have hextra : 0 ≤ ((d1 : Rat) - 1) * (c - a) :=
      Rat.mul_nonneg (by grind only) (by grind only)
    grind only

/-- Row-norm Pinsker gain on `optRowProfile G p_star d2 X Y v` when `S1 ⊆ X` has positive
    row-balance excess `C(S1, Y) ≥ P(S1) + ε0`. -/
theorem sinkhorn_row_norm_gain {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1)
    (X Y : Fin N → Bool) {u v : Fin N → Rat}
    (hu : IsProfile X d1 u)
    (hB_pos : 0 < blockBilin G p_star d1 d2 X Y u v)
    {ε0 : Rat} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    {S1 : Fin N → Bool} (hS1_sub : SubMask S1 X)
    (hgap : normPow d1 (restrictProfile S1 u) / normPow d1 u + ε0 ≤
      blockBilin G p_star d1 d2 S1 Y u v / blockBilin G p_star d1 d2 X Y u v) :
    (1 + ε0 * ε0) * (blockBilin G p_star d1 d2 X Y u v ^ d1 / normPow d1 u ^ (d1 - 1)) ≤
      normPow d1 (optRowProfile G p_star d2 X Y v) := by
  obtain ⟨B, hB_def⟩ : ∃ B, B = blockBilin G p_star d1 d2 X Y u v := ⟨_, rfl⟩
  obtain ⟨U, hU_def⟩ : ∃ U, U = normPow d1 u := ⟨_, rfl⟩
  rw [← hB_def] at hB_pos hgap ⊢
  rw [← hU_def] at hgap ⊢
  have hU_pos : 0 < U := by rw [hU_def]; exact hu.2.2
  have hU_ne : U ≠ 0 := by grind only
  have hB_ne : B ≠ 0 := by grind only
  obtain ⟨a, ha_def⟩ : ∃ a, a = normPow d1 (restrictProfile S1 u) / U := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c, c = blockBilin G p_star d1 d2 S1 Y u v / B := ⟨_, rfl⟩
  rw [← ha_def, ← hc_def] at hgap
  have ha_nn : 0 ≤ a := by
    rw [ha_def]; exact rat_div_nonneg (normPow_nonneg (restrictProfile_nonneg S1 hu.1)) hU_pos
  have ha0 : 0 < a := by
    exact Classical.byContradiction fun hnot => by
      have ha_z : a = 0 := by grind only
      have hnorm_z : normPow d1 (restrictProfile S1 u) = 0 := by
        rw [ha_def] at ha_z
        have hmul := rat_div_mul_cancel (a := normPow d1 (restrictProfile S1 u)) hU_ne
        grind only
      have hu_z : ∀ x, S1 x = true → u x = 0 := by
        intro x hx
        have hsingle : sumFinRat N (fun j => if j = x then restrictProfile S1 u x ^ d1 else 0) ≤
            normPow d1 (restrictProfile S1 u) := by
          unfold normPow; apply sumFinRat_le; intro j
          by_cases hj : j = x
          · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
          · simp only [hj, ↓reduceIte]; exact rat_pow_nonneg (restrictProfile_nonneg S1 hu.1 j) d1
        rw [sumFinRat_single, hnorm_z] at hsingle
        have hpz : restrictProfile S1 u x ^ d1 = 0 := by
          have := rat_pow_nonneg (restrictProfile_nonneg S1 hu.1 x) d1
          grind only
        have hz := rat_eq_zero_of_pow_eq_zero (restrictProfile_nonneg S1 hu.1 x) hpz
        unfold restrictProfile at hz; simp [hx] at hz; exact hz
      have hbilin_z : blockBilin G p_star d1 d2 S1 Y u v = 0 := by
        rw [blockBilin_eq_sum_row]
        have h0 : (fun x : Fin N => if S1 x then u x ^ (d1 - 1) * rowScore G p_star d2 Y v x else 0) =
            fun _ => 0 := by
          funext x; cases hS1x : S1 x
          · simp
          · simp [hu_z x hS1x, rat_zero_pow (by omega : 1 ≤ d1 - 1)]
        rw [h0, sumFinRat_const]; grind only
      have hc_z : c = 0 := by rw [hc_def, hbilin_z]; grind only
      grind only
  let S2 : Fin N → Bool := fun x => X x && !S1 x
  have hXS1 : (fun x => X x && S1 x) = S1 := by
    funext x; cases h1 : S1 x
    · simp
    · simp [hS1_sub x h1]
  have hU_split := normPow_split (by omega) hu S1
  rw [hXS1, ← hU_def] at hU_split
  change U = normPow d1 (restrictProfile S1 u) + normPow d1 (restrictProfile S2 u) at hU_split
  have hB_split := blockBilin_split_left G p_star d1 d2 X S1 Y u v
  rw [hXS1, ← hB_def] at hB_split
  change B = blockBilin G p_star d1 d2 S1 Y u v + blockBilin G p_star d1 d2 S2 Y u v at hB_split
  have ha1 : a < 1 := by
    have ha_le1 : a ≤ 1 := by
      rw [ha_def, rat_div_le_iff hU_pos]
      have hS2_nn : 0 ≤ normPow d1 (restrictProfile S2 u) :=
        normPow_nonneg (restrictProfile_nonneg S2 hu.1)
      grind only
    exact Classical.byContradiction fun hnot => by
      have ha_eq1 : a = 1 := by grind only
      have hnorm2_z : normPow d1 (restrictProfile S2 u) = 0 := by
        rw [ha_def] at ha_eq1
        have hmul := rat_div_mul_cancel (a := normPow d1 (restrictProfile S1 u)) hU_ne
        grind only
      have hu2_z : ∀ x, S2 x = true → u x = 0 := by
        intro x hx
        have hsingle : sumFinRat N (fun j => if j = x then restrictProfile S2 u x ^ d1 else 0) ≤
            normPow d1 (restrictProfile S2 u) := by
          unfold normPow; apply sumFinRat_le; intro j
          by_cases hj : j = x
          · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
          · simp only [hj, ↓reduceIte]; exact rat_pow_nonneg (restrictProfile_nonneg S2 hu.1 j) d1
        rw [sumFinRat_single, hnorm2_z] at hsingle
        have hpz : restrictProfile S2 u x ^ d1 = 0 := by
          have := rat_pow_nonneg (restrictProfile_nonneg S2 hu.1 x) d1
          grind only
        have hz := rat_eq_zero_of_pow_eq_zero (restrictProfile_nonneg S2 hu.1 x) hpz
        unfold restrictProfile at hz; simp [hx] at hz; exact hz
      have hbilin2_z : blockBilin G p_star d1 d2 S2 Y u v = 0 := by
        rw [blockBilin_eq_sum_row]
        have h0 : (fun x : Fin N => if S2 x then u x ^ (d1 - 1) * rowScore G p_star d2 Y v x else 0) =
            fun _ => 0 := by
          funext x; cases hS2x : S2 x
          · simp
          · simp [hu2_z x hS2x, rat_zero_pow (by omega : 1 ≤ d1 - 1)]
        rw [h0, sumFinRat_const]; grind only
      have hc_eq1 : c = 1 := by
        rw [hbilin2_z] at hB_split
        have hB1 : blockBilin G p_star d1 d2 S1 Y u v = B := by grind only
        rw [hc_def, hB1]; grind only
      grind only
  have hnorm_u'_split :
      normPow d1 (optRowProfile G p_star d2 X Y v) =
        sumFinRat N (fun x => if S1 x then posPart (rowScore G p_star d2 Y v x) ^ d1 else 0) +
        sumFinRat N (fun x => if S2 x then posPart (rowScore G p_star d2 Y v x) ^ d1 else 0) := by
    unfold normPow optRowProfile
    rw [← sumFinRat_add]
    apply sumFinRat_congr; intro x
    by_cases hXx : X x = true
    · have hS2x : S2 x = !S1 x := by dsimp only [S2]; simp [hXx]
      rw [hS2x]; simp only [hXx, ↓reduceIte]
      cases S1 x <;> simp <;> grind only
    · have hXf : X x = false := Bool.eq_false_iff.mpr hXx
      have hS1f : S1 x = false := by
        cases h1 : S1 x
        · rfl
        · exact absurd (hS1_sub x h1) hXx
      have hS2f : S2 x = false := by dsimp only [S2]; simp [hXf]
      simp [hXf, hS1f, hS2f, rat_zero_pow (by omega : 1 ≤ d1)]; grind only
  have hcB : blockBilin G p_star d1 d2 S1 Y u v = c * B := by
    rw [hc_def]
    exact (rat_div_mul_cancel hB_ne).symm
  have haU : normPow d1 (restrictProfile S1 u) = a * U := by
    rw [ha_def]
    exact (rat_div_mul_cancel hU_ne).symm
  have hc_pos : 0 < c := by grind only
  have hpart1 : (c ^ d1 / a ^ (d1 - 1)) * (B ^ d1 / U ^ (d1 - 1)) ≤
      sumFinRat N (fun x => if S1 x then posPart (rowScore G p_star d2 Y v x) ^ d1 else 0) := by
    have hh1 := holder_submask_rat hd1 S1 u (fun x => posPart (rowScore G p_star d2 Y v x))
      hu.1 (fun _ => posPart_nonneg _)
    have hle1 : c * B ≤ sumFinRat N (fun x =>
        if S1 x then u x ^ (d1 - 1) * posPart (rowScore G p_star d2 Y v x) else 0) := by
      rw [← hcB, blockBilin_eq_sum_row]
      apply sumFinRat_le; intro x
      cases S1 x
      · simp
      · simp only [↓reduceIte]
        exact rat_mul_le_mul_left (le_posPart _) (rat_pow_nonneg (hu.1 x) _)
    have hcB_nn : 0 ≤ c * B := by
      have := Rat.mul_pos hc_pos hB_pos
      grind only
    have hp1 := Rat.le_trans (rat_pow_le_pow hcB_nn hle1 d1) hh1
    rw [haU, rat_mul_pow, rat_mul_pow, Rat.mul_comm (a ^ (d1 - 1) * U ^ (d1 - 1)) _] at hp1
    have haU_pos : 0 < a ^ (d1 - 1) * U ^ (d1 - 1) :=
      Rat.mul_pos (rat_pow_pos ha0 _) (rat_pow_pos hU_pos _)
    have hdiv := (rat_div_le_iff haU_pos).mpr hp1
    have hap_ne : a ^ (d1 - 1) ≠ 0 := by
      have := rat_pow_pos ha0 (d1 - 1)
      grind only
    have hUp_ne : U ^ (d1 - 1) ≠ 0 := by
      have := rat_pow_pos hU_pos (d1 - 1)
      grind only
    have hrew : (c ^ d1 * B ^ d1) / (a ^ (d1 - 1) * U ^ (d1 - 1)) =
        (c ^ d1 / a ^ (d1 - 1)) * (B ^ d1 / U ^ (d1 - 1)) := by
      grind only
    rw [← hrew]; exact hdiv
  obtain ⟨t2, ht2_def⟩ : ∃ t2, t2 = (if c < 1 then (1 - c) ^ d1 / (1 - a) ^ (d1 - 1) else 0) := ⟨_, rfl⟩
  have hpart2 : t2 * (B ^ d1 / U ^ (d1 - 1)) ≤
      sumFinRat N (fun x => if S2 x then posPart (rowScore G p_star d2 Y v x) ^ d1 else 0) := by
    rw [ht2_def]
    by_cases hc1 : c < 1
    · simp only [hc1, ↓reduceIte]
      have hh2 := holder_submask_rat hd1 S2 u (fun x => posPart (rowScore G p_star d2 Y v x))
        hu.1 (fun _ => posPart_nonneg _)
      have hB2 : blockBilin G p_star d1 d2 S2 Y u v = (1 - c) * B := by
        rw [hcB] at hB_split; grind only
      have hU2 : normPow d1 (restrictProfile S2 u) = (1 - a) * U := by
        rw [haU] at hU_split; grind only
      have hle2 : (1 - c) * B ≤ sumFinRat N (fun x =>
          if S2 x then u x ^ (d1 - 1) * posPart (rowScore G p_star d2 Y v x) else 0) := by
        rw [← hB2, blockBilin_eq_sum_row]
        apply sumFinRat_le; intro x
        cases S2 x
        · simp
        · simp only [↓reduceIte]
          exact rat_mul_le_mul_left (le_posPart _) (rat_pow_nonneg (hu.1 x) _)
      have h1mc_pos : 0 < 1 - c := by grind only
      have h1mcB_nn : 0 ≤ (1 - c) * B := by
        have := Rat.mul_pos h1mc_pos hB_pos
        grind only
      have hp2 := Rat.le_trans (rat_pow_le_pow h1mcB_nn hle2 d1) hh2
      rw [hU2, rat_mul_pow, rat_mul_pow, Rat.mul_comm ((1 - a) ^ (d1 - 1) * U ^ (d1 - 1)) _] at hp2
      have h1ma_pos : 0 < 1 - a := by grind only
      have haU2_pos : 0 < (1 - a) ^ (d1 - 1) * U ^ (d1 - 1) :=
        Rat.mul_pos (rat_pow_pos h1ma_pos _) (rat_pow_pos hU_pos _)
      have hdiv := (rat_div_le_iff haU2_pos).mpr hp2
      have h1map_ne : (1 - a) ^ (d1 - 1) ≠ 0 := by
        have := rat_pow_pos h1ma_pos (d1 - 1)
        grind only
      have hUp_ne : U ^ (d1 - 1) ≠ 0 := by
        have := rat_pow_pos hU_pos (d1 - 1)
        grind only
      have hrew : ((1 - c) ^ d1 * B ^ d1) / ((1 - a) ^ (d1 - 1) * U ^ (d1 - 1)) =
          ((1 - c) ^ d1 / (1 - a) ^ (d1 - 1)) * (B ^ d1 / U ^ (d1 - 1)) := by
        grind only
      rw [← hrew]; exact hdiv
    · simp only [hc1, ↓reduceIte, Rat.zero_mul]
      exact sumFinRat_nonneg (fun x => by
        split
        · exact rat_pow_nonneg (posPart_nonneg _) d1
        · grind only)
  have hpinsker := pinsker_holder_gain hd1 ha0 ha1 hε0 hε1 hgap
  rw [← ht2_def] at hpinsker
  have hBU_pos : 0 < B ^ d1 / U ^ (d1 - 1) :=
    rat_div_pos (rat_pow_pos hB_pos d1) (rat_pow_pos hU_pos (d1 - 1))
  have hm_pin := rat_mul_le_mul_right hpinsker (by grind only : 0 ≤ B ^ d1 / U ^ (d1 - 1))
  rw [hnorm_u'_split]
  grind only

/-- One alternating Sinkhorn step `(u, v) ↦ (u', v')` multiplies `xiVal` by at least
    `1 + d2 * ε0^2` whenever some `SubMask S X` has row-balance discrepancy `> ε0`. -/
theorem sinkhorn_step_gain {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2)
    (X Y : Fin N → Bool) {u v : Fin N → Rat}
    (hu : IsProfile X d1 u) (hv : IsProfile Y d2 v)
    (hB_pos : 0 < blockBilin G p_star d1 d2 X Y u v)
    {ε0 : Rat} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    {S : Fin N → Bool} (hS : SubMask S X)
    (hdisc : ε0 <
      if 0 ≤ blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v -
             normPow d1 (restrictProfile S u) / normPow d1 u
      then blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v -
           normPow d1 (restrictProfile S u) / normPow d1 u
      else normPow d1 (restrictProfile S u) / normPow d1 u -
           blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v) :
    ∃ u' v' : Fin N → Rat,
      IsProfile X d1 u' ∧ IsProfile Y d2 v' ∧
      v' = optColProfile G p_star d1 X Y u' ∧
      (1 + (d2 : Rat) * (ε0 * ε0)) * xiVal G p_star d1 d2 X Y u v ≤
        xiVal G p_star d1 d2 X Y u' v' := by
  have hU_pos : 0 < normPow d1 u := hu.2.2
  have hex_S1 : ∃ S1 : Fin N → Bool, SubMask S1 X ∧
      normPow d1 (restrictProfile S1 u) / normPow d1 u + ε0 ≤
        blockBilin G p_star d1 d2 S1 Y u v / blockBilin G p_star d1 d2 X Y u v := by
    by_cases hpos_d : 0 ≤ blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v -
        normPow d1 (restrictProfile S u) / normPow d1 u
    · simp only [hpos_d, ↓reduceIte] at hdisc
      exact ⟨S, hS, by grind only⟩
    · simp only [hpos_d, ↓reduceIte] at hdisc
      let S_c : Fin N → Bool := fun x => X x && !S x
      have hSc_sub : SubMask S_c X := fun x hx => by
        dsimp only [S_c] at hx; simp only [Bool.and_eq_true] at hx; exact hx.1
      have hXS : (fun x => X x && S x) = S := by
        funext x; cases hSx : S x
        · simp
        · simp [hS x hSx]
      have hB_split := blockBilin_split_left G p_star d1 d2 X S Y u v
      rw [hXS] at hB_split
      have hU_split := normPow_split (by omega) hu S
      rw [hXS] at hU_split
      refine ⟨S_c, hSc_sub, ?_⟩
      have hB_c : blockBilin G p_star d1 d2 S_c Y u v =
          blockBilin G p_star d1 d2 X Y u v - blockBilin G p_star d1 d2 S Y u v := by
        dsimp only [S_c] at *; grind only
      have hU_c : normPow d1 (restrictProfile S_c u) =
          normPow d1 u - normPow d1 (restrictProfile S u) := by
        dsimp only [S_c] at *; grind only
      rw [hB_c, hU_c]
      have hU_ne : normPow d1 u ≠ 0 := by grind only
      have hB_ne : blockBilin G p_star d1 d2 X Y u v ≠ 0 := by grind only
      grind only
  obtain ⟨S1, hS1_sub, hgap⟩ := hex_S1
  have hnorm_u'_lower := sinkhorn_row_norm_gain G p_star hd1 X Y hu hB_pos hε0 hε1 hS1_sub hgap
  let u' := optRowProfile G p_star d2 X Y v
  change (1 + ε0 * ε0) * (blockBilin G p_star d1 d2 X Y u v ^ d1 / normPow d1 u ^ (d1 - 1)) ≤
    normPow d1 u' at hnorm_u'_lower
  have hBU_pos : 0 < blockBilin G p_star d1 d2 X Y u v ^ d1 / normPow d1 u ^ (d1 - 1) :=
    rat_div_pos (rat_pow_pos hB_pos d1) (rat_pow_pos hU_pos (d1 - 1))
  have h1p_pos : 0 < 1 + ε0 * ε0 := by
    have := Rat.mul_pos hε0 hε0
    grind only
  have hu'_pos : 0 < normPow d1 u' := by
    have := Rat.mul_pos h1p_pos hBU_pos
    grind only
  obtain ⟨hu'_prof, heq_u'⟩ := optRowProfile_xiVal_eq G p_star hd1 X Y hv hu'_pos
  have hV_pos : 0 < normPow d2 v ^ (d1 * (d2 - 1)) := rat_pow_pos hv.2.2 _
  have hxi_u'_ge : (1 + (d2 : Rat) * (ε0 * ε0)) * xiVal G p_star d1 d2 X Y u v ≤
      xiVal G p_star d1 d2 X Y u' v := by
    apply rat_le_of_mul_le_mul_right hV_pos
    change ((1 + (d2 : Rat) * (ε0 * ε0)) * xiVal G p_star d1 d2 X Y u v) *
        normPow d2 v ^ (d1 * (d2 - 1)) ≤
      xiVal G p_star d1 d2 X Y (optRowProfile G p_star d2 X Y v) v *
        normPow d2 v ^ (d1 * (d2 - 1))
    rw [heq_u']
    have hlhs_nn : 0 ≤ (1 + ε0 * ε0) * (blockBilin G p_star d1 d2 X Y u v ^ d1 / normPow d1 u ^ (d1 - 1)) := by
      have := Rat.mul_pos h1p_pos hBU_pos
      grind only
    have hUp_ne1 : normPow d1 u ^ (d1 - 1) ≠ 0 := by
      have := rat_pow_pos hU_pos (d1 - 1)
      grind only
    have hp_d2 := rat_pow_le_pow hlhs_nn hnorm_u'_lower d2
    rw [rat_mul_pow,
        rat_div_pow (blockBilin G p_star d1 d2 X Y u v ^ d1) (normPow d1 u ^ (d1 - 1)) hUp_ne1 d2,
        ← rat_pow_mul (blockBilin G p_star d1 d2 X Y u v) d1 d2,
        ← rat_pow_mul (normPow d1 u) (d1 - 1) d2,
        Nat.mul_comm (d1 - 1) d2] at hp_d2
    have hxi_eq : blockBilin G p_star d1 d2 X Y u v ^ (d1 * d2) / normPow d1 u ^ (d2 * (d1 - 1)) =
        xiVal G p_star d1 d2 X Y u v * normPow d2 v ^ (d1 * (d2 - 1)) := by
      unfold xiVal
      rw [posPart_of_nonneg (by grind only : 0 ≤ blockBilin G p_star d1 d2 X Y u v)]
      have hUp_ne2 : normPow d1 u ^ (d2 * (d1 - 1)) ≠ 0 := by
        have := rat_pow_pos hU_pos (d2 * (d1 - 1))
        grind only
      have hVp_ne : normPow d2 v ^ (d1 * (d2 - 1)) ≠ 0 := by grind only
      grind only
    rw [hxi_eq] at hp_d2
    have hbern := bernoulli_rat (x := ε0 * ε0) (by grind only) d2
    have hxi_nn := xiVal_nonneg G p_star d1 d2 X Y hu hv
    have hm_b := rat_mul_le_mul_right hbern
      (Rat.mul_nonneg hxi_nn (by grind only : 0 ≤ normPow d2 v ^ (d1 * (d2 - 1))))
    have hassoc : ((1 + (d2 : Rat) * (ε0 * ε0)) * xiVal G p_star d1 d2 X Y u v) *
        normPow d2 v ^ (d1 * (d2 - 1)) =
        (1 + (d2 : Rat) * (ε0 * ε0)) *
          (xiVal G p_star d1 d2 X Y u v * normPow d2 v ^ (d1 * (d2 - 1))) := by
      grind only
    rw [hassoc]
    exact Rat.le_trans hm_b hp_d2
  let v' := optColProfile G p_star d1 X Y u'
  have hcol_b := col_holder_bound G p_star hd2 X Y hu'_prof hv
  have hxi_u'_pos : 0 < xiVal G p_star d1 d2 X Y u' v := by
    have hxi_uv_pos : 0 < xiVal G p_star d1 d2 X Y u v := by
      unfold xiVal
      rw [posPart_of_nonneg (by grind only : 0 ≤ blockBilin G p_star d1 d2 X Y u v)]
      exact rat_div_pos (rat_pow_pos hB_pos _) (Rat.mul_pos (rat_pow_pos hU_pos _) hV_pos)
    have hd2_pos : (0 : Rat) < (d2 : Rat) := by exact_mod_cast (by omega : 0 < d2)
    have hfac_pos : 0 < 1 + (d2 : Rat) * (ε0 * ε0) := by
      have := Rat.mul_pos hd2_pos (Rat.mul_pos hε0 hε0)
      grind only
    have := Rat.mul_pos hfac_pos hxi_uv_pos
    grind only
  have hv'_pos : 0 < normPow d2 v' := by
    have hlhs_pos : 0 < xiVal G p_star d1 d2 X Y u' v * normPow d1 u' ^ (d2 * (d1 - 1)) :=
      Rat.mul_pos hxi_u'_pos (rat_pow_pos hu'_prof.2.2 _)
    have hpow_pos : 0 < normPow d2 v' ^ d1 := by
      change 0 < normPow d2 (optColProfile G p_star d1 X Y u') ^ d1
      grind only
    exact Classical.byContradiction fun hnot => by
      have hz : normPow d2 v' = 0 := by
        have hnn := normPow_nonneg (d := d2) (optColProfile_nonneg G p_star d1 X Y u')
        dsimp only [v'] at hnot ⊢
        grind only
      rw [hz, rat_zero_pow (by omega : 1 ≤ d1)] at hpow_pos
      grind only
  obtain ⟨hv'_prof, heq_v'⟩ := optColProfile_xiVal_eq G p_star hd2 X Y hu'_prof hv'_pos
  have hxi_v'_ge : xiVal G p_star d1 d2 X Y u' v ≤ xiVal G p_star d1 d2 X Y u' v' := by
    apply rat_le_of_mul_le_mul_right (rat_pow_pos hu'_prof.2.2 (d2 * (d1 - 1)))
    change xiVal G p_star d1 d2 X Y u' v * normPow d1 u' ^ (d2 * (d1 - 1)) ≤
      xiVal G p_star d1 d2 X Y u' (optColProfile G p_star d1 X Y u') * normPow d1 u' ^ (d2 * (d1 - 1))
    rw [heq_v']
    exact hcol_b
  exact ⟨u', v', hu'_prof, hv'_prof, rfl, Rat.le_trans hxi_u'_ge hxi_v'_ge⟩

/-- **Claim 5.2 `(M1)` (`sinkhorn_stationary_exists`):**
    For any `0 < ε0 ≤ 1` and `0 < target` with `HasPotentialAtLeast G p_star d1 d2 X Y target`,
    finite-step Sinkhorn ascent reaches a column-optimal profile pair `(u, v)` with
    `target ≤ xiVal G p_star d1 d2 X Y u v` and row-balance discrepancy `≤ ε0` on ALL `SubMask S X`. -/
theorem sinkhorn_stationary_exists {N : Nat} (G : SimpleGraph N) {p_star : Rat}
    (hp0 : 0 < p_star)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2)
    (X Y : Fin N → Bool) {target ε0 : Rat}
    (htarget : 0 < target) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hpot : HasPotentialAtLeast G p_star d1 d2 X Y target) :
    ∃ u v : Fin N → Rat,
      IsProfile X d1 u ∧ IsProfile Y d2 v ∧
      v = optColProfile G p_star d1 X Y u ∧
      target ≤ xiVal G p_star d1 d2 X Y u v ∧
      ∀ S : Fin N → Bool, SubMask S X →
        normPow d1 (restrictProfile S u) / normPow d1 u - ε0 ≤
          blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v ∧
        blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v ≤
          normPow d1 (restrictProfile S u) / normPow d1 u + ε0 := by
  obtain ⟨u0, v0, hu0, hv0, hxi0⟩ := hpot
  let v_init := optColProfile G p_star d1 X Y u0
  have hcol0 := col_holder_bound G p_star hd2 X Y hu0 hv0
  have hv_init_pos : 0 < normPow d2 v_init := by
    have hlhs : 0 < xiVal G p_star d1 d2 X Y u0 v0 * normPow d1 u0 ^ (d2 * (d1 - 1)) :=
      Rat.mul_pos (by grind only) (rat_pow_pos hu0.2.2 _)
    have hpow : 0 < normPow d2 v_init ^ d1 := by
      change 0 < normPow d2 (optColProfile G p_star d1 X Y u0) ^ d1
      grind only
    exact Classical.byContradiction fun hnot => by
      have hz : normPow d2 v_init = 0 := by
        have hnn := normPow_nonneg (d := d2) (optColProfile_nonneg G p_star d1 X Y u0)
        dsimp only [v_init] at hnot ⊢
        grind only
      rw [hz, rat_zero_pow (by omega : 1 ≤ d1)] at hpow
      grind only
  obtain ⟨hv_init_prof, heq_init⟩ := optColProfile_xiVal_eq G p_star hd2 X Y hu0 hv_init_pos
  have hxi_init : target ≤ xiVal G p_star d1 d2 X Y u0 v_init := by
    have hle : xiVal G p_star d1 d2 X Y u0 v0 ≤ xiVal G p_star d1 d2 X Y u0 v_init := by
      apply rat_le_of_mul_le_mul_right (rat_pow_pos hu0.2.2 (d2 * (d1 - 1)))
      change xiVal G p_star d1 d2 X Y u0 v0 * normPow d1 u0 ^ (d2 * (d1 - 1)) ≤
        xiVal G p_star d1 d2 X Y u0 (optColProfile G p_star d1 X Y u0) * normPow d1 u0 ^ (d2 * (d1 - 1))
      rw [heq_init]; exact hcol0
    exact Rat.le_trans hxi0 hle
  let δ_step := (d2 : Rat) * (ε0 * ε0) * target
  have hδ_pos : 0 < δ_step := by
    dsimp only [δ_step]
    have hd2_pos : (0 : Rat) < (d2 : Rat) := by exact_mod_cast (by omega : 0 < d2)
    exact Rat.mul_pos (Rat.mul_pos hd2_pos (Rat.mul_pos hε0 hε0)) htarget
  let B_max := ((maskCard X : Nat) : Rat) ^ d2 * ((maskCard Y : Nat) : Rat) ^ d1
  obtain ⟨K_fuel, hK_gt⟩ := rat_exists_nat_gt (B_max / δ_step)
  have hloop : ∀ (fuel : Nat) (u v : Fin N → Rat),
      IsProfile X d1 u → IsProfile Y d2 v →
      v = optColProfile G p_star d1 X Y u →
      target + (((K_fuel - fuel : Nat) : Rat)) * δ_step ≤ xiVal G p_star d1 d2 X Y u v →
      ∃ u_f v_f : Fin N → Rat,
        IsProfile X d1 u_f ∧ IsProfile Y d2 v_f ∧
        v_f = optColProfile G p_star d1 X Y u_f ∧
        target ≤ xiVal G p_star d1 d2 X Y u_f v_f ∧
        ∀ S : Fin N → Bool, SubMask S X →
          normPow d1 (restrictProfile S u_f) / normPow d1 u_f - ε0 ≤
            blockBilin G p_star d1 d2 S Y u_f v_f / blockBilin G p_star d1 d2 X Y u_f v_f ∧
          blockBilin G p_star d1 d2 S Y u_f v_f / blockBilin G p_star d1 d2 X Y u_f v_f ≤
            normPow d1 (restrictProfile S u_f) / normPow d1 u_f + ε0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro u v hu hv _ hxi_cur
      exfalso
      rw [Nat.sub_zero] at hxi_cur
      have hub := xiVal_upper_bound G hp0 hd1 hd2 X Y hu hv
      have hK_mul : B_max < (K_fuel : Rat) * δ_step := (rat_div_lt_iff hδ_pos).mp hK_gt
      dsimp only [B_max] at hK_mul
      grind only
    | succ f' ih =>
      intro u v hu hv hv_eq hxi_cur
      have hxi_ge_target : target ≤ xiVal G p_star d1 d2 X Y u v := by
        have hnn : 0 ≤ (((K_fuel - (f' + 1) : Nat) : Rat)) * δ_step :=
          Rat.mul_nonneg (by exact_mod_cast Nat.zero_le (K_fuel - (f' + 1))) (by grind only)
        grind only
      by_cases hall : ∀ S : Fin N → Bool, SubMask S X →
          normPow d1 (restrictProfile S u) / normPow d1 u - ε0 ≤
            blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v ∧
          blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v ≤
            normPow d1 (restrictProfile S u) / normPow d1 u + ε0
      · exact ⟨u, v, hu, hv, hv_eq, hxi_ge_target, hall⟩
      · have hex_bad : ∃ S : Fin N → Bool, SubMask S X ∧
            ε0 < (if 0 ≤ blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v -
                         normPow d1 (restrictProfile S u) / normPow d1 u
                  then blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v -
                       normPow d1 (restrictProfile S u) / normPow d1 u
                  else normPow d1 (restrictProfile S u) / normPow d1 u -
                       blockBilin G p_star d1 d2 S Y u v / blockBilin G p_star d1 d2 X Y u v) := by
          exact Classical.byContradiction fun hno =>
            hall fun S hS => Classical.byContradiction fun hnot_S => by
              apply hno
              refine ⟨S, hS, ?_⟩
              split <;> grind only
        obtain ⟨S_bad, hS_bad, hdisc⟩ := hex_bad
        have hB_eq_V : blockBilin G p_star d1 d2 X Y u v = normPow d2 v := by
          rw [hv_eq]
          have hb := optColProfile_exact_balance G p_star d1 hd2 X Y Y (fun _ h => h) u
          have hrest : normPow d2 (restrictProfile Y (optColProfile G p_star d1 X Y u)) =
              normPow d2 (optColProfile G p_star d1 X Y u) := by
            rw [normPow_restrict_eq (by omega)]; unfold normPow
            apply sumFinRat_congr; intro y
            unfold optColProfile
            cases Y y
            · simp [rat_zero_pow (by omega : 1 ≤ d2)]
            · simp
          rw [hrest] at hb
          rw [← hv_eq] at hb ⊢
          exact hb
        have hB_pos : 0 < blockBilin G p_star d1 d2 X Y u v := by rw [hB_eq_V]; exact hv.2.2
        obtain ⟨u', v', hu', hv', hv'_eq, hgain⟩ :=
          sinkhorn_step_gain G p_star hd1 hd2 X Y hu hv hB_pos hε0 hε1 hS_bad hdisc
        by_cases hKf : f' + 1 ≤ K_fuel
        · have hsub_cast : (((K_fuel - f' : Nat) : Rat)) = (((K_fuel - (f' + 1) : Nat) : Rat)) + 1 := by
            have hnat : K_fuel - f' = (K_fuel - (f' + 1)) + 1 := by omega
            rw [hnat]; exact_mod_cast rfl
          have hxi_next : target + (((K_fuel - f' : Nat) : Rat)) * δ_step ≤
              xiVal G p_star d1 d2 X Y u' v' := by
            rw [hsub_cast]
            have hextra : δ_step ≤ ((d2 : Rat) * (ε0 * ε0)) * xiVal G p_star d1 d2 X Y u v := by
              dsimp only [δ_step]
              have hd2_nn : (0 : Rat) ≤ (d2 : Rat) * (ε0 * ε0) :=
                Rat.mul_nonneg (by exact_mod_cast Nat.zero_le d2) (rat_sq_nonneg ε0)
              have hm := rat_mul_le_mul_left hxi_ge_target hd2_nn
              grind only
            grind only
          exact ih u' v' hu' hv' hv'_eq hxi_next
        · have hz2 : K_fuel - f' = 0 := by omega
          have hxi_next : target + (((K_fuel - f' : Nat) : Rat)) * δ_step ≤
              xiVal G p_star d1 d2 X Y u' v' := by
            rw [hz2]
            have hc0 : ((0 : Nat) : Rat) = 0 := by exact_mod_cast rfl
            rw [hc0]
            have hd2_nn : (0 : Rat) ≤ (d2 : Rat) * (ε0 * ε0) :=
              Rat.mul_nonneg (by exact_mod_cast Nat.zero_le d2) (rat_sq_nonneg ε0)
            have hextra : 0 ≤ ((d2 : Rat) * (ε0 * ε0)) * xiVal G p_star d1 d2 X Y u v :=
              Rat.mul_nonneg hd2_nn (xiVal_nonneg G p_star d1 d2 X Y hu hv)
            grind only
          exact ih u' v' hu' hv' hv'_eq hxi_next
  refine hloop K_fuel u0 v_init hu0 hv_init_prof rfl ?_
  rw [Nat.sub_self]
  have hc0 : ((0 : Nat) : Rat) = 0 := by exact_mod_cast rfl
  rw [hc0]; grind only

/-- **Claim 5.2 `(M2)` (`colOpt_exists_pivot`):**
    At any column-optimal `(u, v)` (`v = optColProfile G p_star d1 X Y u`) with `IsProfile X d1 u`
    and `IsProfile Y d2 v`, there exists `v_piv` with `X v_piv = true`, `0 < u v_piv`, and
    `p_star * normPow d2 v < normPow d2 (restrictProfile (redPageMask G Y v_piv) v)`. -/
theorem colOpt_exists_pivot {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2)
    (X Y : Fin N → Bool) {u v : Fin N → Rat}
    (hu : IsProfile X d1 u) (hv : IsProfile Y d2 v)
    (hv_eq : v = optColProfile G p_star d1 X Y u) :
    ∃ v_piv : Fin N, X v_piv = true ∧ 0 < u v_piv ∧
      p_star * normPow d2 v < normPow d2 (restrictProfile (redPageMask G Y v_piv) v) := by
  have hpos_sum : 0 < sumFinRat N (fun y => if Y y then v y ^ d2 * colScore G p_star d1 X u y else 0) := by
    obtain ⟨y0, hy0_pos⟩ := sumFinRat_exists_pos hv.2.2
    have hYy0 : Y y0 = true := by
      cases h : Y y0
      · rw [hv.2.1 y0 h, rat_zero_pow (by omega : 1 ≤ d2)] at hy0_pos
        grind only
      · rfl
    have hvy0 : 0 < v y0 := by
      exact Classical.byContradiction fun hnot => by
        have hz : v y0 = 0 := by
          have := hv.1 y0
          grind only
        rw [hz, rat_zero_pow (by omega : 1 ≤ d2)] at hy0_pos
        grind only
    have hterm_eq : ∀ y : Fin N,
        (if Y y then v y ^ d2 * colScore G p_star d1 X u y else 0) =
        (if Y y then posPart (colScore G p_star d1 X u y) ^ (d2 + 1) else 0) := by
      intro y; rw [hv_eq]; unfold optColProfile
      cases Y y
      · simp
      · simp [posPart_pow_succ_mul_self (by omega : 1 ≤ d2)]
    rw [sumFinRat_congr hterm_eq]
    have hsingle : sumFinRat N (fun y =>
        if y = y0 then posPart (colScore G p_star d1 X u y0) ^ (d2 + 1) else 0) ≤
        sumFinRat N (fun y => if Y y then posPart (colScore G p_star d1 X u y) ^ (d2 + 1) else 0) := by
      apply sumFinRat_le; intro y
      by_cases hy : y = y0
      · subst hy; simp only [hYy0, ↓reduceIte]; exact Rat.le_refl
      · simp only [hy, ↓reduceIte]
        split
        · exact rat_pow_nonneg (posPart_nonneg _) (d2 + 1)
        · grind only
    rw [sumFinRat_single] at hsingle
    have hcy0 : posPart (colScore G p_star d1 X u y0) = v y0 := by
      rw [hv_eq]; unfold optColProfile; simp [hYy0]
    rw [hcy0] at hsingle
    have := rat_pow_pos hvy0 (d2 + 1)
    grind only
  have hswap : sumFinRat N (fun y => if Y y then v y ^ d2 * colScore G p_star d1 X u y else 0) =
      sumFinRat N (fun x => if X x then u x ^ (d1 - 1) *
        (normPow d2 (restrictProfile (redPageMask G Y x) v) - p_star * normPow d2 v) else 0) := by
    unfold colScore
    have hlhs : (fun y : Fin N => if Y y then v y ^ d2 *
          sumFinRat N (fun x => if X x then u x ^ (d1 - 1) * (chi G x y - p_star) else 0) else 0) =
        (fun y : Fin N => sumFinRat N (fun x =>
          if X x && Y y then u x ^ (d1 - 1) * (v y ^ d2 * (chi G x y - p_star)) else 0)) := by
      funext y; cases Y y
      · have h0 : (fun x : Fin N =>
            if (X x && false) = true then u x ^ (d1 - 1) * (v y ^ d2 * (chi G x y - p_star)) else 0) =
            fun _ => 0 := by
          funext x; simp
        rw [h0, sumFinRat_const]; simp
      · simp only [Bool.and_true, ↓reduceIte, ← sumFinRat_mul_left]
        apply sumFinRat_congr; intro x
        cases X x <;> simp <;> grind only
    rw [hlhs, sumFinRat_swap]
    apply sumFinRat_congr; intro x
    cases hXx : X x
    · have h0 : (fun y : Fin N =>
          if (false && Y y) = true then u x ^ (d1 - 1) * (v y ^ d2 * (chi G x y - p_star)) else 0) =
          fun _ => 0 := by
        funext y; simp
      rw [h0, sumFinRat_const]; simp
    · simp only [Bool.true_and]
      have hpull : sumFinRat N (fun y => if Y y = true then u x ^ (d1 - 1) * (v y ^ d2 * (chi G x y - p_star)) else 0) =
          u x ^ (d1 - 1) * sumFinRat N (fun y => if Y y = true then v y ^ d2 * (chi G x y - p_star) else 0) := by
        rw [← sumFinRat_mul_left]
        apply sumFinRat_congr; intro y
        cases Y y <;> simp
      rw [hpull]
      congr 1
      rw [normPow_restrict_eq (by omega)]
      have hnormY : normPow d2 v = sumFinRat N (fun y => if Y y then v y ^ d2 else 0) := by
        unfold normPow; apply sumFinRat_congr; intro y
        cases hYy : Y y
        · simp [hv.2.1 y hYy, rat_zero_pow (by omega : 1 ≤ d2)]
        · simp
      rw [hnormY, ← sumFinRat_mul_left, ← sumFinRat_sub]
      apply sumFinRat_congr; intro y
      unfold redPageMask chi
      cases Y y <;> cases G.adj x y <;> simp <;> grind only
  rw [hswap] at hpos_sum
  obtain ⟨v_piv, hv_pos⟩ := sumFinRat_exists_pos hpos_sum
  cases hXv : X v_piv
  · simp [hXv] at hv_pos
  · simp [hXv] at hv_pos
    have huv_pos : 0 < u v_piv := by
      exact Classical.byContradiction fun hnot => by
        have hz : u v_piv = 0 := by
          have := hu.1 v_piv
          grind only
        rw [hz, rat_zero_pow (by omega : 1 ≤ d1 - 1)] at hv_pos
        grind only
    have hup_pos : 0 < u v_piv ^ (d1 - 1) := rat_pow_pos huv_pos (d1 - 1)
    have hdiff_pos : 0 < normPow d2 (restrictProfile (redPageMask G Y v_piv) v) - p_star * normPow d2 v := by
      exact Classical.byContradiction fun hnot => by
        have hle : normPow d2 (restrictProfile (redPageMask G Y v_piv) v) - p_star * normPow d2 v ≤ 0 := by
          grind only
        have hm := rat_mul_nonpos_of_nonneg_of_nonpos (by grind only : 0 ≤ u v_piv ^ (d1 - 1)) hle
        grind only
    exact ⟨v_piv, hXv, huv_pos, by grind only⟩

/-- **Claim 5.2 `(M3)` (1-Block Restriction Formula, `one_block_reweight_eq`):**
    For `S ⊆ X` with `a = P(S) > 0` and `T ⊆ Y` with `q = Q(T) > 0`, restricting `(u, v)` to `(S, T)`
    satisfies `xiVal G p_star d1 d2 S T (restrictProfile S u) (restrictProfile T v) =
    a ^ d2 * q ^ d1 * posPart (C(S, T) / (a * q)) ^ (d1 * d2) * xiVal G p_star d1 d2 X Y u v`. -/
theorem one_block_reweight_eq {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2)
    {X Y S T : Fin N → Bool} {u v : Fin N → Rat}
    (hu : IsProfile X d1 u) (hv : IsProfile Y d2 v)
    (hB_pos : 0 < blockBilin G p_star d1 d2 X Y u v)
    (hS_pos : 0 < normPow d1 (restrictProfile S u))
    (hT_pos : 0 < normPow d2 (restrictProfile T v)) :
    IsProfile S d1 (restrictProfile S u) ∧
    IsProfile T d2 (restrictProfile T v) ∧
    xiVal G p_star d1 d2 S T (restrictProfile S u) (restrictProfile T v) =
      (normPow d1 (restrictProfile S u) / normPow d1 u) ^ d2 *
      (normPow d2 (restrictProfile T v) / normPow d2 v) ^ d1 *
      posPart ((blockBilin G p_star d1 d2 S T u v / blockBilin G p_star d1 d2 X Y u v) /
        ((normPow d1 (restrictProfile S u) / normPow d1 u) *
         (normPow d2 (restrictProfile T v) / normPow d2 v))) ^ (d1 * d2) *
      xiVal G p_star d1 d2 X Y u v := by
  have huS : IsProfile S d1 (restrictProfile S u) :=
    ⟨restrictProfile_nonneg S hu.1,
     fun x hx => by unfold restrictProfile; simp [hx],
     hS_pos⟩
  have hvT : IsProfile T d2 (restrictProfile T v) :=
    ⟨restrictProfile_nonneg T hv.1,
     fun y hy => by unfold restrictProfile; simp [hy],
     hT_pos⟩
  refine ⟨huS, hvT, ?_⟩
  let U := normPow d1 u
  let V := normPow d2 v
  let US := normPow d1 (restrictProfile S u)
  let VT := normPow d2 (restrictProfile T v)
  let B := blockBilin G p_star d1 d2 X Y u v
  let BST := blockBilin G p_star d1 d2 S T u v
  have hU_pos : 0 < U := hu.2.2
  have hV_pos : 0 < V := hv.2.2
  let a := US / U
  let q := VT / V
  have ha_pos : 0 < a := rat_div_pos hS_pos hU_pos
  have hq_pos : 0 < q := rat_div_pos hT_pos hV_pos
  have haq_pos : 0 < a * q := Rat.mul_pos ha_pos hq_pos
  have hU_ne : U ≠ 0 := by grind only
  have hV_ne : V ≠ 0 := by grind only
  have hUS_eq : US = a * U := by
    dsimp only [a]
    exact (rat_div_mul_cancel hU_ne).symm
  have hVT_eq : VT = q * V := by
    dsimp only [q]
    exact (rat_div_mul_cancel hV_ne).symm
  unfold xiVal
  rw [blockBilin_restrict_self]
  change posPart BST ^ (d1 * d2) / (US ^ (d2 * (d1 - 1)) * VT ^ (d1 * (d2 - 1))) =
    a ^ d2 * q ^ d1 * posPart ((BST / B) / (a * q)) ^ (d1 * d2) *
      (posPart B ^ (d1 * d2) / (U ^ (d2 * (d1 - 1)) * V ^ (d1 * (d2 - 1))))
  rw [posPart_of_nonneg (by grind only : 0 ≤ B)]
  have hpos_id : posPart BST = (a * q * B) * posPart ((BST / B) / (a * q)) := by
    have haqB_pos : 0 < a * q * B := Rat.mul_pos haq_pos hB_pos
    rw [← posPart_mul_nonneg (by grind only : 0 ≤ a * q * B)]
    congr 1
    have hB_ne : B ≠ 0 := by grind only
    have haq_ne : a * q ≠ 0 := by grind only
    grind only
  rw [hpos_id, rat_mul_pow, rat_mul_pow, rat_mul_pow, hUS_eq, hVT_eq, rat_mul_pow, rat_mul_pow]
  have he1 := exp_split_d1 (d1 := d1) (d2 := d2) (by omega)
  have he2 := exp_split_d2 (d1 := d1) (d2 := d2) (by omega)
  have hap : a ^ (d1 * d2) = a ^ (d2 * (d1 - 1)) * a ^ d2 := by
    conv => lhs; rw [he1]
    exact rat_pow_add _ _ _
  have hqp : q ^ (d1 * d2) = q ^ (d1 * (d2 - 1)) * q ^ d1 := by
    conv => lhs; rw [he2]
    exact rat_pow_add _ _ _
  rw [hap, hqp]
  have ha_p_ne : a ^ (d2 * (d1 - 1)) ≠ 0 := by
    have := rat_pow_pos ha_pos (d2 * (d1 - 1))
    grind only
  have hq_p_ne : q ^ (d1 * (d2 - 1)) ≠ 0 := by
    have := rat_pow_pos hq_pos (d1 * (d2 - 1))
    grind only
  have hU_p_ne : U ^ (d2 * (d1 - 1)) ≠ 0 := by
    have := rat_pow_pos hU_pos (d2 * (d1 - 1))
    grind only
  have hV_p_ne : V ^ (d1 * (d2 - 1)) ≠ 0 := by
    have := rat_pow_pos hV_pos (d1 * (d2 - 1))
    grind only
  grind only

/-! ## Section 6: Claim 5.1 (`claim_5_1_pivot_dichotomy`) -/

theorem kappaCert_d1_ge_two (c : KappaCert) : 2 ≤ c.d1 :=
  Nat.mul_le_mul c.h_nat.2.2.1 c.h_nat.2.1

theorem kappaCert_d2_ge_two (c : KappaCert) : 2 ≤ c.d2 :=
  Nat.mul_le_mul c.h_nat.2.2.1 c.h_nat.1

theorem kappaCert_M_ge_two (c : KappaCert) : 2 ≤ c.M :=
  kappaCert_d2_ge_two c

theorem kappaCert_d1_mul_d2_ge_four (c : KappaCert) : 4 ≤ c.d1 * c.d2 :=
  Nat.mul_le_mul (kappaCert_d1_ge_two c) (kappaCert_d2_ge_two c)

theorem phiApprox_at_zero (c : KappaCert) : phiApprox c.M c.p_star 0 = 1 := by
  unfold phiApprox fApprox
  have h1 : 1 + (0 : Rat) / (c.M : Rat) = 1 := by grind only
  have h2 : 1 + (-(c.p_star * 0) / (1 - c.p_star)) / (c.M : Rat) = 1 := by grind only
  rw [h1, h2, posPart_of_nonneg (by grind only), rat_one_pow]
  grind only

theorem fApprox_neg_zero (M : Nat) (b : Rat) : fApprox M (-(b * 0) / (1 - b)) = 1 := by
  unfold fApprox
  have h1 : 1 + (-(b * 0) / (1 - b)) / (M : Rat) = 1 := by grind only
  rw [h1, posPart_of_nonneg (by grind only), rat_one_pow]

/-- Consequence of `kappaCert_refutes_both_fail` at `(b := c.mu, η := 0)`:
    `(c.r_lam + epsPiv) ^ c.d2 < (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1`. -/
theorem kappaCert_red_gap_pos (c : KappaCert) :
    (c.r_lam + epsPiv) ^ c.d2 < (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1 := by
  have hmu0 : 0 < c.mu := c.h_param.2.2.1
  have hmu1 : c.mu < 1 := c.h_param.2.2.2.1
  have hd1_ge2 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
  have hphi0 := phiApprox_at_zero c
  have hf0 := fApprox_neg_zero c.M c.mu
  have hBlue0 : c.mu ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star 0) ^ c.d1 < c.mu ^ c.d2 := by
    rw [hphi0]
    have heps : (1 - epsBlue) * 1 < 1 := by unfold epsBlue; grind only
    have heps_nn : 0 ≤ (1 - epsBlue) * 1 := by unfold epsBlue; grind only
    have hpow_lt : ((1 - epsBlue) * 1) ^ c.d1 < 1 := by
      have h := rat_pow_lt_pow heps_nn heps (by omega : 1 ≤ c.d1)
      rw [rat_one_pow] at h; exact h
    have hm := rat_mul_lt_mul_left hpow_lt (rat_pow_pos hmu0 c.d2)
    grind only
  exact Classical.byContradiction fun hnot => by
    have hle : (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1 ≤ (c.r_lam + epsPiv) ^ c.d2 := by grind only
    have hRed0 : (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1 *
        fApprox c.M (-(c.mu * 0) / (1 - c.mu)) ^ c.d1 ≤ (c.r_lam + epsPiv) ^ c.d2 := by
      rw [hf0, rat_one_pow]; grind only
    exact kappaCert_refutes_both_fail c hmu0 hmu1 (by grind only) hBlue0 hRed0

/-- Upper bound `C(X_B, Y_R)^d1 ≤ b * |X|` at column-optimal `(u, v)` when `0 ≤ b ≤ 1` and
    `xiVal G p_star d1 d2 X Y u v ≥ |Y|^d1`. -/
theorem block_contrib_le_weight_card {N : Nat} (G : SimpleGraph N) {p_star : Rat}
    (hp0 : 0 < p_star)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2)
    {X Y S T : Fin N → Bool} (hS : SubMask S X) (hT : SubMask T Y)
    {u v : Fin N → Rat} (hu : IsProfile X d1 u) (hv : IsProfile Y d2 v)
    (hv_eq : v = optColProfile G p_star d1 X Y u)
    (hPhi_Y : ((maskCard Y : Nat) : Rat) ^ d1 ≤ xiVal G p_star d1 d2 X Y u v)
    (hc_nn : 0 ≤ blockBilin G p_star d1 d2 S T u v / normPow d2 v) :
    (blockBilin G p_star d1 d2 S T u v / normPow d2 v) ^ d1 ≤
      (normPow d1 (restrictProfile S u) / normPow d1 u) * ((maskCard X : Nat) : Rat) := by
  let U := normPow d1 u
  let V := normPow d2 v
  let US := normPow d1 (restrictProfile S u)
  let BST := blockBilin G p_star d1 d2 S T u v
  have hU_pos : 0 < U := hu.2.2
  have hV_pos : 0 < V := hv.2.2
  have hV_ne : V ≠ 0 := by grind only
  have hX_nn : (0 : Rat) ≤ ((maskCard X : Nat) : Rat) := by exact_mod_cast Nat.zero_le (maskCard X)
  have hY_nn : (0 : Rat) ≤ ((maskCard Y : Nat) : Rat) := by exact_mod_cast Nat.zero_le (maskCard Y)
  have hBST_nn : 0 ≤ BST := by
    have hm := rat_mul_le_mul_right hc_nn (by grind only : 0 ≤ V)
    have hmul : (BST / V) * V = BST := rat_div_mul_cancel hV_ne
    grind only
  let Su := sumFinRat N (fun x => if S x then u x ^ (d1 - 1) else 0)
  let Sv := sumFinRat N (fun y => if Y y then v y ^ (d2 - 1) else 0)
  have hSu_nn : 0 ≤ Su := sumFinRat_nonneg (fun x => by
    split
    · exact rat_pow_nonneg (hu.1 x) _
    · grind only)
  have hSv_nn : 0 ≤ Sv := sumFinRat_nonneg (fun y => by
    split
    · exact rat_pow_nonneg (hv.1 y) _
    · grind only)
  have hBST_le : BST ≤ Su * Sv := by
    have hprod : Su * Sv = sumFinRat N (fun x => sumFinRat N (fun y =>
        if S x && Y y then u x ^ (d1 - 1) * v y ^ (d2 - 1) else 0)) := by
      dsimp only [Su, Sv]
      rw [← sumFinRat_mul_right]
      apply sumFinRat_congr; intro x
      cases S x
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, Rat.zero_mul, sumFinRat_const]
        grind only
      · simp only [Bool.true_and, ↓reduceIte, ← sumFinRat_mul_left]
        apply sumFinRat_congr; intro y
        cases Y y <;> simp <;> grind only
    rw [hprod]; dsimp only [BST]; unfold blockBilin
    apply sumFinRat_le; intro x; apply sumFinRat_le; intro y
    cases hSx : S x
    · simp
    · cases hTy : T y
      · simp
        split
        · exact Rat.mul_nonneg (rat_pow_nonneg (hu.1 x) _) (rat_pow_nonneg (hv.1 y) _)
        · grind only
      · simp only [hT y hTy, Bool.and_self, ↓reduceIte]
        have hchi : chi G x y - p_star ≤ 1 := by
          unfold chi
          split <;> grind only
        have hnn := Rat.mul_nonneg (rat_pow_nonneg (hu.1 x) (d1 - 1)) (rat_pow_nonneg (hv.1 y) (d2 - 1))
        have hm := rat_mul_le_mul_left hchi hnn
        grind only
  have hhu : Su ^ d1 ≤ US ^ (d1 - 1) * ((maskCard X : Nat) : Rat) := by
    have hh := holder_submask_rat hd1 S u (fun _ => 1) hu.1 (fun _ => by grind only)
    have h1 : (fun i : Fin N => if S i then u i ^ (d1 - 1) * 1 else 0) =
        (fun i => if S i then u i ^ (d1 - 1) else 0) := by
      funext i; cases S i <;> simp <;> grind only
    have h2 : sumFinRat N (fun i => if S i then (1 : Rat) ^ d1 else 0) = ((maskCard S : Nat) : Rat) := by
      rw [maskCard_toRat]; apply sumFinRat_congr; intro i; cases S i <;> simp [rat_one_pow]
    rw [h1, h2] at hh
    have hm_card : ((maskCard S : Nat) : Rat) ≤ ((maskCard X : Nat) : Rat) :=
      by exact_mod_cast (maskCard_mono hS)
    have hm := rat_mul_le_mul_left hm_card
      (rat_pow_nonneg (normPow_nonneg (d := d1) (restrictProfile_nonneg S hu.1)) (d1 - 1))
    exact Rat.le_trans hh hm
  have hhv : Sv ^ d2 ≤ V ^ (d2 - 1) * ((maskCard Y : Nat) : Rat) := by
    have hh := holder_submask_rat hd2 Y v (fun _ => 1) hv.1 (fun _ => by grind only)
    have h1 : (fun i : Fin N => if Y i then v i ^ (d2 - 1) * 1 else 0) =
        (fun i => if Y i then v i ^ (d2 - 1) else 0) := by
      funext i; cases Y i <;> simp <;> grind only
    have h2 : sumFinRat N (fun i => if Y i then (1 : Rat) ^ d2 else 0) = ((maskCard Y : Nat) : Rat) := by
      rw [maskCard_toRat]; apply sumFinRat_congr; intro i; cases Y i <;> simp [rat_one_pow]
    have h3 : normPow d2 (restrictProfile Y v) = V := by
      dsimp only [V]; rw [normPow_restrict_eq (by omega)]; unfold normPow
      apply sumFinRat_congr; intro y
      cases hYy : Y y
      · simp [hv.2.1 y hYy, rat_zero_pow (by omega : 1 ≤ d2)]
      · simp
    rw [h1, h2, h3] at hh
    exact hh
  have hV_eq : normPow d2 (optColProfile G p_star d1 X Y u) = V := by dsimp only [V]; rw [← hv_eq]
  obtain ⟨_, heq_col⟩ := optColProfile_xiVal_eq G p_star hd2 X Y hu (by rw [hV_eq]; exact hV_pos)
  rw [← hv_eq] at heq_col
  have hYU_le_V : ((maskCard Y : Nat) : Rat) ^ d1 * U ^ (d2 * (d1 - 1)) ≤ V ^ d1 := by
    have hm := rat_mul_le_mul_right hPhi_Y (rat_pow_nonneg (by grind only : 0 ≤ U) (d2 * (d1 - 1)))
    change ((maskCard Y : Nat) : Rat) ^ d1 * U ^ (d2 * (d1 - 1)) ≤
      xiVal G p_star d1 d2 X Y u v * U ^ (d2 * (d1 - 1)) at hm
    rw [heq_col] at hm; exact hm
  have hSv_pow : Sv ^ (d1 * d2) ≤ V ^ (d1 * (d2 - 1)) * ((maskCard Y : Nat) : Rat) ^ d1 := by
    rw [Nat.mul_comm d1 d2, rat_pow_mul Sv d2 d1]
    have hp := rat_pow_le_pow (rat_pow_nonneg hSv_nn d2) hhv d1
    rw [rat_mul_pow, ← rat_pow_mul V (d2 - 1) d1, Nat.mul_comm (d2 - 1) d1] at hp
    exact hp
  have hSu_pow : Su ^ (d1 * d2) ≤ US ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2 := by
    rw [rat_pow_mul Su d1 d2]
    have hp := rat_pow_le_pow (rat_pow_nonneg hSu_nn d1) hhu d2
    rw [rat_mul_pow, ← rat_pow_mul US (d1 - 1) d2, Nat.mul_comm (d1 - 1) d2] at hp
    exact hp
  have hp_BST : BST ^ (d1 * d2) ≤
      (US ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2) *
      (V ^ (d1 * (d2 - 1)) * ((maskCard Y : Nat) : Rat) ^ d1) := by
    have h1 := rat_pow_le_pow hBST_nn hBST_le (d1 * d2)
    rw [rat_mul_pow] at h1
    have h2 := rat_mul_le_mul hSu_pow hSv_pow
      (rat_pow_nonneg hSu_nn _)
      (Rat.mul_nonneg (rat_pow_nonneg (by grind only : 0 ≤ V) _) (rat_pow_nonneg hY_nn d1))
    exact Rat.le_trans h1 h2
  have hUS_nn : 0 ≤ US := normPow_nonneg (restrictProfile_nonneg S hu.1)
  have hb_le1 : US / U ≤ 1 := by
    rw [rat_div_le_iff hU_pos]
    have hsplit := normPow_split (by omega) hu S
    have hXS : (fun x => X x && S x) = S := by
      funext x; cases h1 : S x
      · simp
      · simp [hS x h1]
    rw [hXS] at hsplit
    have h2_nn : 0 ≤ normPow d1 (restrictProfile (fun x => X x && !S x) u) :=
      normPow_nonneg (restrictProfile_nonneg _ hu.1)
    dsimp only [U, US] at *; grind only
  have hm_U := rat_mul_le_mul_right hp_BST (rat_pow_nonneg (by grind only : 0 ≤ U) (d2 * (d1 - 1)))
  have hrhs_V : ((US ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2) *
      (V ^ (d1 * (d2 - 1)) * ((maskCard Y : Nat) : Rat) ^ d1)) * U ^ (d2 * (d1 - 1)) ≤
      (US ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2) * V ^ (d1 * d2) := by
    have hVp : V ^ (d1 * (d2 - 1)) * V ^ d1 = V ^ (d1 * d2) := by
      have he2 := exp_split_d2 (d1 := d1) (d2 := d2) (by omega)
      conv => rhs; rw [he2]
      exact (rat_pow_add _ _ _).symm
    have hm1 := rat_mul_le_mul_left hYU_le_V
      (Rat.mul_nonneg
        (Rat.mul_nonneg (rat_pow_nonneg hUS_nn (d2 * (d1 - 1))) (rat_pow_nonneg hX_nn d2))
        (rat_pow_nonneg (by grind only : 0 ≤ V) (d1 * (d2 - 1))))
    have hassoc1 : ((US ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2) *
        (V ^ (d1 * (d2 - 1)) * ((maskCard Y : Nat) : Rat) ^ d1)) * U ^ (d2 * (d1 - 1)) =
        ((US ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2) * V ^ (d1 * (d2 - 1))) *
        (((maskCard Y : Nat) : Rat) ^ d1 * U ^ (d2 * (d1 - 1))) := by grind only
    have hassoc2 : ((US ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2) * V ^ (d1 * (d2 - 1))) *
        V ^ d1 = (US ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2) * V ^ (d1 * d2) := by
      rw [← hVp]; grind only
    rw [hassoc1]; rw [hassoc2] at hm1; exact hm1
  have hcomb := Rat.le_trans hm_U hrhs_V
  have hdiv_d2 : ((BST / V) ^ d1) ^ d2 ≤ ((US / U) ^ (d1 - 1) * ((maskCard X : Nat) : Rat)) ^ d2 := by
    rw [← rat_pow_mul (BST / V) d1 d2,
        rat_div_pow BST V hV_ne (d1 * d2),
        rat_mul_pow, ← rat_pow_mul (US / U) (d1 - 1) d2, Nat.mul_comm (d1 - 1) d2,
        rat_div_pow US U (by grind only) (d2 * (d1 - 1))]
    rw [rat_div_le_iff (rat_pow_pos hV_pos (d1 * d2))]
    apply rat_le_of_mul_le_mul_right (rat_pow_pos hU_pos (d2 * (d1 - 1)))
    have hUp_ne : U ^ (d2 * (d1 - 1)) ≠ 0 := by
      have := rat_pow_pos hU_pos (d2 * (d1 - 1))
      grind only
    have hEq0 := rat_div_mul_cancel (a := US ^ (d2 * (d1 - 1))) hUp_ne
    have hEq : (((US ^ (d2 * (d1 - 1)) / U ^ (d2 * (d1 - 1))) * ((maskCard X : Nat) : Rat) ^ d2) *
        V ^ (d1 * d2)) * U ^ (d2 * (d1 - 1)) =
        (US ^ (d2 * (d1 - 1)) * ((maskCard X : Nat) : Rat) ^ d2) * V ^ (d1 * d2) := by
      grind only
    rw [hEq]; exact hcomb
  have hroot := rat_le_of_pow_le_pow
    (rat_pow_nonneg hc_nn d1)
    (Rat.mul_nonneg (rat_pow_nonneg (rat_div_nonneg hUS_nn hU_pos) (d1 - 1)) hX_nn)
    (by omega : 1 ≤ d2) hdiv_d2
  have hanti := rat_pow_anti_exp (rat_div_nonneg hUS_nn hU_pos) hb_le1 (by omega : 1 ≤ d1 - 1)
  rw [rat_pow_one_eq] at hanti
  have hm_card := rat_mul_le_mul_right hanti hX_nn
  exact Rat.le_trans hroot hm_card

/-- A priori positive Sinkhorn tolerance `ε0` and Blue-weight floor `b_min > 0` for Claim 5.1,
    depending ONLY on `c : KappaCert` and `cardX = maskCard X ≥ 1` (with zero `if-then-else` leaks). -/
theorem claim_5_1_choose_eps0 (c : KappaCert) {cardX : Nat} (hX : 1 ≤ cardX) :
    ∃ b_min ε0 : Rat,
      0 < b_min ∧ 0 < ε0 ∧ ε0 ≤ 1 ∧
      (c.M : Rat) * ε0 ≤ b_min * epsBlue ∧
      (c.M : Rat) * ε0 ≤ c.r_lam * (1 - c.p_star) ∧
      ∀ (b q c_BR : Rat),
        0 ≤ b → b < 1 → c.p_star < q →
        (1 - b) ^ c.d2 * q ^ c.d1 * posPart ((q - c_BR) / ((1 - b) * q)) ^ (c.d1 * c.d2) ≤
          (c.r_lam + epsPiv) ^ c.d2 →
        (0 < c_BR → c_BR ^ c.d1 ≤ b * (cardX : Rat)) →
        b_min ≤ b := by
  have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
  have hd2 : 2 ≤ c.d2 := kappaCert_d2_ge_two c
  have hd12_nat : 4 ≤ c.d1 * c.d2 := kappaCert_d1_mul_d2_ge_four c
  have hM_nat : 2 ≤ c.M := kappaCert_M_ge_two c
  have hp0 : 0 < c.p_star := c.p_star_pos
  have hp1 : c.p_star < 1 := c.p_star_lt_one
  have hmu0 : 0 < c.mu := c.h_param.2.2.1
  have hmu1 : c.mu < 1 := c.h_param.2.2.2.1
  have hrlam0 : 0 < c.r_lam := c.h_param.2.2.2.2.2
  have hX_pos : (0 : Rat) < (cardX : Rat) := by exact_mod_cast (by omega : 0 < cardX)
  have hgap_lt := kappaCert_red_gap_pos c
  obtain ⟨gap_red, hgap_def⟩ : ∃ g, g = (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1 - (c.r_lam + epsPiv) ^ c.d2 := ⟨_, rfl⟩
  have hgap_pos : 0 < gap_red := by rw [hgap_def]; grind only
  have hgap_le : gap_red ≤ (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1 := by
    rw [hgap_def]
    have hnn := rat_pow_nonneg (by unfold epsPiv; grind only : 0 ≤ c.r_lam + epsPiv) c.d2
    grind only
  have hd12_pos : (0 : Rat) < (((c.d1 * c.d2 : Nat) : Rat)) := by exact_mod_cast (by omega : 0 < c.d1 * c.d2)
  have hd12_ge1 : (1 : Rat) ≤ (((c.d1 * c.d2 : Nat) : Rat)) := by exact_mod_cast (by omega : 1 ≤ c.d1 * c.d2)
  have hbase_mu_pos : 0 < (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1 :=
    Rat.mul_pos (rat_pow_pos (by grind only) c.d2) (rat_pow_pos hp0 c.d1)
  obtain ⟨denom_cmin, hden_def⟩ :
      ∃ d, d = (2 : Rat) * (((c.d1 * c.d2 : Nat) : Rat)) * ((1 - c.mu) ^ c.d2 * c.p_star ^ c.d1) := ⟨_, rfl⟩
  have hden_pos : 0 < denom_cmin := by
    rw [hden_def]
    exact Rat.mul_pos (Rat.mul_pos (by grind only) hd12_pos) hbase_mu_pos
  obtain ⟨c_min, hcmin_def⟩ : ∃ cm, cm = (c.p_star * gap_red) / denom_cmin := ⟨_, rfl⟩
  have hcmin_pos : 0 < c_min := by
    rw [hcmin_def]; exact rat_div_pos (Rat.mul_pos hp0 hgap_pos) hden_pos
  have hcmin_lt_p : c_min < c.p_star := by
    rw [hcmin_def, rat_div_lt_iff hden_pos, hden_def]
    have hm1 := rat_mul_le_mul_right hd12_ge1 (by grind only : 0 ≤ (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1)
    have hfac : gap_red < (2 : Rat) * (((c.d1 * c.d2 : Nat) : Rat)) * ((1 - c.mu) ^ c.d2 * c.p_star ^ c.d1) := by
      grind only
    have hm2 := rat_mul_lt_mul_left hfac hp0
    grind only
  have hcmin_val : ((1 - c.mu) ^ c.d2 * c.p_star ^ c.d1) *
      (1 - (((c.d1 * c.d2 : Nat) : Rat)) * (c_min / c.p_star)) =
      (c.r_lam + epsPiv) ^ c.d2 + gap_red / 2 := by
    rw [hcmin_def, hden_def, hgap_def]
    have hp_ne : c.p_star ≠ 0 := by grind only
    have hd12_ne : (((c.d1 * c.d2 : Nat) : Rat)) ≠ 0 := by grind only
    have hbase_ne : (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1 ≠ 0 := by grind only
    grind only
  obtain ⟨b_min, hbmin_pos, hbmin_le1, hbmin_le2⟩ :=
    rat_min_exists (c.mu / 2) (c_min ^ c.d1 / (cardX : Rat))
      (rat_div_pos hmu0 (by grind only))
      (rat_div_pos (rat_pow_pos hcmin_pos c.d1) hX_pos)
  have hM_pos : (0 : Rat) < (c.M : Rat) := by exact_mod_cast (by omega : 0 < c.M)
  have hepsB_pos : 0 < epsBlue := by unfold epsBlue; grind only
  obtain ⟨e12, he12_pos, he12_le1, he12_le2⟩ :=
    rat_min_exists ((b_min * epsBlue) / (c.M : Rat)) ((c.r_lam * (1 - c.p_star)) / (c.M : Rat))
      (rat_div_pos (Rat.mul_pos hbmin_pos hepsB_pos) hM_pos)
      (rat_div_pos (Rat.mul_pos hrlam0 (by grind only)) hM_pos)
  obtain ⟨ε0, hε0_pos, hε0_le_e12, hε0_le1⟩ :=
    rat_min_exists e12 1 he12_pos (by grind only)
  have hMε_b : (c.M : Rat) * ε0 ≤ b_min * epsBlue := by
    have h1 : ε0 ≤ (b_min * epsBlue) / (c.M : Rat) := Rat.le_trans hε0_le_e12 he12_le1
    have h2 := (rat_le_div_iff hM_pos).mp h1
    grind only
  have hMε_r : (c.M : Rat) * ε0 ≤ c.r_lam * (1 - c.p_star) := by
    have h1 : ε0 ≤ (c.r_lam * (1 - c.p_star)) / (c.M : Rat) := Rat.le_trans hε0_le_e12 he12_le2
    have h2 := (rat_le_div_iff hM_pos).mp h1
    grind only
  refine ⟨b_min, ε0, hbmin_pos, hε0_pos, hε0_le1, hMε_b, hMε_r, ?_⟩
  intro b q c_BR hb_nn hb_lt1 hq_gt_p hRed_master hcard_bound
  by_cases hb_half : c.mu / 2 ≤ b
  · exact Rat.le_trans hbmin_le1 hb_half
  · have h1mb_pos : 0 < 1 - b := by grind only
    have hq_pos : 0 < q := by grind only
    have h1mb_ge : (1 - c.mu) ^ c.d2 ≤ (1 - b) ^ c.d2 :=
      rat_pow_le_pow (by grind only) (by grind only) c.d2
    have hcBR_gt : c_min < c_BR := by
      exact Classical.byContradiction fun hnot => by
        have hcBR_le : c_BR ≤ c_min := by grind only
        have hratio_ge : 1 - c_min / c.p_star ≤ (q - c_BR) / ((1 - b) * q) := by
          by_cases hcBR_neg : c_BR ≤ 0
          · have h1 : 1 ≤ (q - c_BR) / ((1 - b) * q) := by
              rw [rat_le_div_iff (Rat.mul_pos h1mb_pos hq_pos)]
              have hm := rat_mul_le_mul_right (by grind only : 1 - b ≤ 1) (by grind only : 0 ≤ q)
              grind only
            have h2 : 0 ≤ c_min / c.p_star := rat_div_nonneg (by grind only) hp0
            grind only
          · have hcBR_pos : 0 < c_BR := by grind only
            have h1 : 1 - c_min / c.p_star ≤ 1 - c_BR / q := by
              have hd1_le : c_BR / q ≤ c_BR / c.p_star := by
                rw [rat_div_le_iff hq_pos]
                have hc_div_nn : 0 ≤ c_BR / c.p_star := rat_div_nonneg (by grind only : 0 ≤ c_BR) hp0
                have hm := rat_mul_le_mul_left (by grind only : c.p_star ≤ q) hc_div_nn
                have hcan : (c_BR / c.p_star) * c.p_star = c_BR :=
                  rat_div_mul_cancel (by grind only : c.p_star ≠ 0)
                grind only
              have hd2_le : c_BR / c.p_star ≤ c_min / c.p_star := rat_div_le_div_right hcBR_le hp0
              grind only
            have h2 : 1 - c_BR / q ≤ (q - c_BR) / ((1 - b) * q) := by
              have hqc : 0 ≤ q - c_BR := by grind only
              rw [rat_le_div_iff (Rat.mul_pos h1mb_pos hq_pos)]
              have hq_ne : q ≠ 0 := by grind only
              have hid : (1 - c_BR / q) * ((1 - b) * q) = (1 - b) * (q - c_BR) := by grind only
              rw [hid]
              have hm := rat_mul_le_mul_right (by grind only : 1 - b ≤ 1) hqc
              grind only
            exact Rat.le_trans h1 h2
        have hp_mono := rat_pow_le_pow (posPart_nonneg _) (posPart_mono hratio_ge) (c.d1 * c.d2)
        have hsub_lip := posPart_pow_sub_le (A := 1) (δ := c_min / c.p_star)
          (by grind only) (rat_div_nonneg (by grind only) hp0) (c.d1 * c.d2)
        rw [posPart_of_nonneg (by grind only : (0 : Rat) ≤ 1), rat_one_pow] at hsub_lip
        have hpow_ge : 1 - (((c.d1 * c.d2 : Nat) : Rat)) * (c_min / c.p_star) ≤
            posPart ((q - c_BR) / ((1 - b) * q)) ^ (c.d1 * c.d2) := by grind only
        have hq_pow : c.p_star ^ c.d1 ≤ q ^ c.d1 := rat_pow_le_pow (by grind only) (by grind only) c.d1
        have hbase_ge : (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1 ≤ (1 - b) ^ c.d2 * q ^ c.d1 :=
          rat_mul_le_mul h1mb_ge hq_pow
            (rat_pow_nonneg (by grind only) c.d2)
            (rat_pow_nonneg (by grind only) c.d1)
        have hprod_ge : ((1 - c.mu) ^ c.d2 * c.p_star ^ c.d1) *
            (1 - (((c.d1 * c.d2 : Nat) : Rat)) * (c_min / c.p_star)) ≤
            (1 - b) ^ c.d2 * q ^ c.d1 * posPart ((q - c_BR) / ((1 - b) * q)) ^ (c.d1 * c.d2) :=
          rat_mul_le_mul hbase_ge hpow_ge (by grind only) (rat_pow_nonneg (posPart_nonneg _) _)
        rw [hcmin_val] at hprod_ge
        grind only
    have hcBR_pos : 0 < c_BR := by grind only
    have hblk := hcard_bound hcBR_pos
    have hcmin_pow : c_min ^ c.d1 ≤ c_BR ^ c.d1 :=
      rat_pow_le_pow (by grind only) (by grind only) c.d1
    have hb2_le : c_min ^ c.d1 / (cardX : Rat) ≤ b := by
      rw [rat_div_le_iff hX_pos]
      exact Rat.le_trans hcmin_pow hblk
    exact Rat.le_trans hbmin_le2 hb2_le

/-- 1-block Blue upper bound (`η = 0`) when Blue fails on `(X_B, Y)` at stationary `(u, v)`. -/
theorem claim_5_1_blue_one_block {N : Nat} (c : KappaCert) (G : SimpleGraph N)
    {X Y X_B : Fin N → Bool} {u v : Fin N → Rat}
    (hu : IsProfile X c.d1 u) (hv : IsProfile Y c.d2 v)
    (hB_eq_V : blockBilin G c.p_star c.d1 c.d2 X Y u v = normPow c.d2 v)
    (hUS_B_pos : 0 < normPow c.d1 (restrictProfile X_B u))
    {b δ_row ε0 Phi : Rat}
    (hb_def : b = normPow c.d1 (restrictProfile X_B u) / normPow c.d1 u)
    (hPhi_def : Phi = xiVal G c.p_star c.d1 c.d2 X Y u v)
    (hPhi_pos : 0 < Phi)
    (hε0_pos : 0 < ε0)
    (hδ_def : blockBilin G c.p_star c.d1 c.d2 X_B Y u v / normPow c.d2 v = b + δ_row)
    (hδ_lo : -ε0 ≤ δ_row)
    (hMε_div_b : ((c.M : Rat) * ε0) / b ≤ epsBlue)
    (hNoBlue : ¬ HasPotentialAtLeast G c.p_star c.d1 c.d2 X_B Y (c.mu ^ c.d2 * Phi)) :
    b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star 0) ^ c.d1 < c.mu ^ c.d2 := by
  have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
  have hd2 : 2 ≤ c.d2 := kappaCert_d2_ge_two c
  have hM_eq_d2 : c.M = c.d2 := rfl
  rw [phiApprox_at_zero c]
  have hU_pos : 0 < normPow c.d1 u := hu.2.2
  have hV_pos : 0 < normPow c.d2 v := hv.2.2
  have hb_pos : 0 < b := by rw [hb_def]; exact rat_div_pos hUS_B_pos hU_pos
  have hb_nn : 0 ≤ b := by grind only
  have hB_pos : 0 < blockBilin G c.p_star c.d1 c.d2 X Y u v := by rw [hB_eq_V]; exact hV_pos
  have hVY_eq : normPow c.d2 (restrictProfile Y v) = normPow c.d2 v := by
    rw [normPow_restrict_eq (by omega)]; unfold normPow
    apply sumFinRat_congr; intro y
    cases hYy : Y y
    · simp [hv.2.1 y hYy, rat_zero_pow (by omega : 1 ≤ c.d2)]
    · simp
  obtain ⟨huB_prof, hvY_prof, h1blk_B⟩ :=
    one_block_reweight_eq G c.p_star hd1 hd2 hu hv hB_pos hUS_B_pos (by rw [hVY_eq]; exact hV_pos)
  rw [hB_eq_V, hVY_eq, ← hb_def, ← hPhi_def, hδ_def] at h1blk_B
  have hV_ne : normPow c.d2 v ≠ 0 := by grind only
  have hb_ne : b ≠ 0 := by grind only
  have hVV : normPow c.d2 v / normPow c.d2 v = 1 := by grind only
  have hratio_B : (b + δ_row) / (b * 1) = 1 + δ_row / b := by grind only
  rw [hVV, rat_one_pow, hratio_B] at h1blk_B
  have hpos_ge : 1 - epsBlue ≤ posPart (1 + δ_row / b) ^ c.d2 := by
    have hstep1 : 1 - ε0 / b ≤ 1 + δ_row / b := by
      have hd := rat_div_le_div_right hδ_lo hb_pos
      have hneg : (-ε0) / b = -(ε0 / b) := by grind only
      grind only
    have hp1 := rat_pow_le_pow (posPart_nonneg _) (posPart_mono hstep1) c.d2
    have hlip := posPart_pow_sub_le (A := 1) (δ := ε0 / b)
      (by grind only) (rat_div_nonneg (by grind only) hb_pos) c.d2
    rw [posPart_of_nonneg (by grind only : (0 : Rat) ≤ 1), rat_one_pow] at hlip
    have hMeq : (c.d2 : Rat) * (ε0 / b) = ((c.M : Rat) * ε0) / b := by
      rw [hM_eq_d2]; grind only
    grind only
  have hp_d1 := rat_pow_le_pow (by unfold epsBlue; grind only) hpos_ge c.d1
  rw [← rat_pow_mul, Nat.mul_comm c.d2 c.d1] at hp_d1
  have hxi_B_ge : b ^ c.d2 * ((1 - epsBlue) * 1) ^ c.d1 * Phi ≤
      xiVal G c.p_star c.d1 c.d2 X_B Y (restrictProfile X_B u) (restrictProfile Y v) := by
    rw [h1blk_B]
    have h1 : ((1 - epsBlue) * 1) ^ c.d1 = (1 - epsBlue) ^ c.d1 := by grind only
    rw [h1]
    have hm1 := rat_mul_le_mul_left hp_d1 (rat_pow_nonneg hb_nn c.d2)
    have hm2 := rat_mul_le_mul_right hm1 (by grind only : 0 ≤ Phi)
    have hsimp : b ^ c.d2 * 1 * posPart (1 + δ_row / b) ^ (c.d1 * c.d2) * Phi =
        (b ^ c.d2 * posPart (1 + δ_row / b) ^ (c.d1 * c.d2)) * Phi := by grind only
    rw [hsimp]; exact hm2
  have hxi_B_lt : xiVal G c.p_star c.d1 c.d2 X_B Y (restrictProfile X_B u) (restrictProfile Y v) <
      c.mu ^ c.d2 * Phi :=
    Classical.byContradiction fun hge => hNoBlue ⟨_, _, huB_prof, hvY_prof, by grind only⟩
  have hm_lt : Phi * (b ^ c.d2 * ((1 - epsBlue) * 1) ^ c.d1) < Phi * c.mu ^ c.d2 := by grind only
  exact rat_lt_of_mul_lt_mul_left (by grind only : 0 ≤ Phi) hm_lt

theorem rat_pow_pred_mul (x : Rat) {d : Nat} (hd : 1 ≤ d) :
    x ^ d = x ^ (d - 1) * x := by
  have hd_eq : d = (d - 1) + 1 := by omega
  conv => lhs; rw [hd_eq]
  rw [Rat.pow_succ]

theorem rat_cancel_pow_pred {A q C V qp Vp : Rat} (hq : qp ≠ 0) (hV : Vp ≠ 0) :
    (A * (qp * q) * C * (Vp * V)) / (qp * Vp) = A * q * C * V := by
  grind only

theorem rat_blue_arg2_eq {b q δ η M V B2 : Rat}
    (hb : b ≠ 0) (h1q : 1 - q ≠ 0) (hM : M ≠ 0)
    (hsp : (b + δ) * V = b * q * (1 + η / M) * V + B2) :
    B2 = b * (1 - q) * (1 + (-(q * η) / (1 - q)) / M + δ / (b * (1 - q))) * V := by
  grind only

theorem rat_eta_recover {b q c_BR M : Rat} (hbq : b * q ≠ 0) (hM : M ≠ 0) :
    c_BR = b * q * (1 + ((M * (c_BR - b * q)) / (b * q)) / M) := by
  grind only

theorem rat_red_arg_eq {b q c_BR η M : Rat}
    (h1b : 1 - b ≠ 0) (hq : q ≠ 0) (hc : c_BR = b * q * (1 + η / M)) :
    (q - c_BR) / ((1 - b) * q) = 1 + (-(b * η) / (1 - b)) / M := by
  rw [hc]; grind only

theorem rat_ratio_R_eq {b δ : Rat} (h1b : 1 - b ≠ 0) :
    (1 - (b + δ)) / ((1 - b) * 1) = 1 - δ / (1 - b) := by
  grind only

theorem rat_mul_div_assoc_eq (a b c : Rat) : a * (b / c) = (a * b) / c := by
  grind only

theorem rat_cancel_1q {q M ε0 b : Rat} (h1q : 1 - q ≠ 0) (hb : b ≠ 0) :
    (1 - q) * (M * (ε0 / (b * (1 - q)))) = (M * ε0) / b := by
  grind only

/-- 2-block Blue upper bound on `(X_B, Y_R ⊔ Y_notR)` via column Hölder optimization (`optColProfile`). -/
theorem claim_5_1_blue_two_block {N : Nat} (c : KappaCert) (G : SimpleGraph N)
    {X Y X_B Y_R : Fin N → Bool} (hYR_sub : SubMask Y_R Y)
    {u v : Fin N → Rat} (hu : IsProfile X c.d1 u) (hv : IsProfile Y c.d2 v)
    (hv_eq : v = optColProfile G c.p_star c.d1 X Y u)
    (hUS_B_pos : 0 < normPow c.d1 (restrictProfile X_B u))
    {b q c_BR δ_row ε0 η Phi : Rat}
    (hb_pos : 0 < b) (hq_gt_p : c.p_star < q) (hq_lt1 : q < 1)
    (hη_nn : 0 ≤ η)
    (hPhi_def : Phi = xiVal G c.p_star c.d1 c.d2 X Y u v)
    (hPhi_pos : 0 < Phi)
    (hUS_B_eq : normPow c.d1 (restrictProfile X_B u) = b * normPow c.d1 u)
    (hqV_eq : normPow c.d2 (restrictProfile Y_R v) = q * normPow c.d2 v)
    (hBYR_eq : blockBilin G c.p_star c.d1 c.d2 X_B Y_R u v = c_BR * normPow c.d2 v)
    (hBXB_eq : blockBilin G c.p_star c.d1 c.d2 X_B Y u v = (b + δ_row) * normPow c.d2 v)
    (hcBR_eta : c_BR = b * q * (1 + η / (c.M : Rat)))
    (hε0_nn : 0 ≤ ε0)
    (hδ_lo : -ε0 ≤ δ_row)
    (hMε_div_b : ((c.M : Rat) * ε0) / b ≤ epsBlue)
    (hNoBlue : ¬ HasPotentialAtLeast G c.p_star c.d1 c.d2 X_B Y (c.mu ^ c.d2 * Phi)) :
    b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1 < c.mu ^ c.d2 := by
  have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
  have hd2 : 2 ≤ c.d2 := kappaCert_d2_ge_two c
  have hM_nat : 2 ≤ c.M := kappaCert_M_ge_two c
  have hM_eq_d2 : c.M = c.d2 := rfl
  have hp0 : 0 < c.p_star := c.p_star_pos
  have hp1 : c.p_star < 1 := c.p_star_lt_one
  have hM_pos : (0 : Rat) < (c.M : Rat) := by exact_mod_cast (by omega : 0 < c.M)
  have hU_pos : 0 < normPow c.d1 u := hu.2.2
  have hV_pos : 0 < normPow c.d2 v := hv.2.2
  have hb_nn : 0 ≤ b := by grind only
  have hq_pos : 0 < q := by grind only
  have h1mq_pos : 0 < 1 - q := by grind only
  have hbq_nn : 0 ≤ b * q := Rat.mul_nonneg hb_nn (by grind only)
  let u_B := restrictProfile X_B u
  have huB_prof : IsProfile X_B c.d1 u_B :=
    ⟨restrictProfile_nonneg X_B hu.1,
     fun x hx => by dsimp only [u_B]; unfold restrictProfile; simp [hx],
     hUS_B_pos⟩
  let Y_notR : Fin N → Bool := fun y => Y y && !Y_R y
  have hYYR : (fun y => Y y && Y_R y) = Y_R := by
    funext y; cases h1 : Y_R y
    · simp
    · simp [hYR_sub y h1]
  have hnorm_vB_split :
      normPow c.d2 (optColProfile G c.p_star c.d1 X_B Y u_B) =
        sumFinRat N (fun y => if Y_R y then posPart (colScore G c.p_star c.d1 X_B u_B y) ^ c.d2 else 0) +
        sumFinRat N (fun y => if Y_notR y then posPart (colScore G c.p_star c.d1 X_B u_B y) ^ c.d2 else 0) := by
    unfold normPow optColProfile
    rw [← sumFinRat_add]
    apply sumFinRat_congr; intro y
    by_cases hYy : Y y = true
    · have hYnR : Y_notR y = !Y_R y := by dsimp only [Y_notR]; simp [hYy]
      rw [hYnR]; simp only [hYy, ↓reduceIte]
      cases Y_R y <;> simp <;> grind only
    · have hYf : Y y = false := Bool.eq_false_iff.mpr hYy
      have hYRf : Y_R y = false := by
        cases h1 : Y_R y
        · rfl
        · exact absurd (hYR_sub y h1) hYy
      have hYnRf : Y_notR y = false := by dsimp only [Y_notR]; simp [hYf]
      simp [hYf, hYRf, hYnRf, rat_zero_pow (by omega : 1 ≤ c.d2)]; grind only
  have hcol_uB : ∀ y, colScore G c.p_star c.d1 X_B u_B y = colScore G c.p_star c.d1 X_B u y := by
    intro y; dsimp only [u_B]; unfold colScore restrictProfile
    apply sumFinRat_congr; intro x
    cases X_B x <;> simp
  -- Block 1 (`Y_R`):
  have hblk1 : b ^ c.d2 * q * fApprox c.M η * normPow c.d2 v ≤
      sumFinRat N (fun y => if Y_R y then posPart (colScore G c.p_star c.d1 X_B u_B y) ^ c.d2 else 0) := by
    have hh1 := holder_submask_rat hd2 Y_R v
      (fun y => posPart (colScore G c.p_star c.d1 X_B u_B y)) hv.1 (fun _ => posPart_nonneg _)
    have hB1 : blockBilin G c.p_star c.d1 c.d2 X_B Y_R u v =
        b * q * (1 + η / (c.M : Rat)) * normPow c.d2 v := by
      rw [hBYR_eq, hcBR_eta]
    have hle1 : b * q * (1 + η / (c.M : Rat)) * normPow c.d2 v ≤
        sumFinRat N (fun y =>
          if Y_R y then v y ^ (c.d2 - 1) * posPart (colScore G c.p_star c.d1 X_B u_B y) else 0) := by
      rw [← hB1, blockBilin_eq_sum_col]
      apply sumFinRat_le; intro y
      cases Y_R y
      · simp
      · simp only [↓reduceIte, hcol_uB y]
        exact rat_mul_le_mul_left (le_posPart _) (rat_pow_nonneg (hv.1 y) _)
    have h1_nn : 0 ≤ 1 + η / (c.M : Rat) := by
      have := rat_div_nonneg hη_nn hM_pos
      grind only
    have hlhs_nn : 0 ≤ b * q * (1 + η / (c.M : Rat)) * normPow c.d2 v :=
      Rat.mul_nonneg (Rat.mul_nonneg hbq_nn h1_nn) (by grind only)
    have hp1 := Rat.le_trans (rat_pow_le_pow hlhs_nn hle1 c.d2) hh1
    rw [hqV_eq, rat_mul_pow, rat_mul_pow, rat_mul_pow, rat_mul_pow,
        Rat.mul_comm (q ^ (c.d2 - 1) * normPow c.d2 v ^ (c.d2 - 1)) _] at hp1
    have hf_eq : (1 + η / (c.M : Rat)) ^ c.d2 = fApprox c.M η := by
      unfold fApprox; rw [posPart_of_nonneg h1_nn]; rfl
    rw [hf_eq] at hp1
    have hqV_pow_pos : 0 < q ^ (c.d2 - 1) * normPow c.d2 v ^ (c.d2 - 1) :=
      Rat.mul_pos (rat_pow_pos hq_pos _) (rat_pow_pos hV_pos _)
    have hdiv := (rat_div_le_iff hqV_pow_pos).mpr hp1
    have hqp := rat_pow_pred_mul q (by omega : 1 ≤ c.d2)
    have hVp := rat_pow_pred_mul (normPow c.d2 v) (by omega : 1 ≤ c.d2)
    have hqp_ne : q ^ (c.d2 - 1) ≠ 0 := by
      have := rat_pow_pos hq_pos (c.d2 - 1)
      grind only
    have hVp_ne : normPow c.d2 v ^ (c.d2 - 1) ≠ 0 := by
      have := rat_pow_pos hV_pos (c.d2 - 1)
      grind only
    have hrew2 : (b ^ c.d2 * q ^ c.d2 * fApprox c.M η * normPow c.d2 v ^ c.d2) /
        (q ^ (c.d2 - 1) * normPow c.d2 v ^ (c.d2 - 1)) =
        b ^ c.d2 * q * fApprox c.M η * normPow c.d2 v := by
      rw [hqp, hVp]
      exact rat_cancel_pow_pred hqp_ne hVp_ne
    rw [← hrew2]; exact hdiv
  -- Block 2 (`Y_notR`):
  have hblk2 : b ^ c.d2 * ((1 - q) * fApprox c.M (-(q * η) / (1 - q)) - epsBlue) * normPow c.d2 v ≤
      sumFinRat N (fun y => if Y_notR y then posPart (colScore G c.p_star c.d1 X_B u_B y) ^ c.d2 else 0) := by
    have hh2 := holder_submask_rat hd2 Y_notR v
      (fun y => posPart (colScore G c.p_star c.d1 X_B u_B y)) hv.1 (fun _ => posPart_nonneg _)
    have hV_sp := normPow_split (by omega) hv Y_R
    rw [hYYR, hqV_eq] at hV_sp
    change normPow c.d2 v = q * normPow c.d2 v + normPow c.d2 (restrictProfile Y_notR v) at hV_sp
    have h1qV : normPow c.d2 (restrictProfile Y_notR v) = (1 - q) * normPow c.d2 v := by grind only
    have hB_XB_sp := blockBilin_split_right G c.p_star c.d1 c.d2 X_B Y Y_R u v
    rw [hYYR, hBXB_eq, hBYR_eq, hcBR_eta] at hB_XB_sp
    change (b + δ_row) * normPow c.d2 v =
      b * q * (1 + η / (c.M : Rat)) * normPow c.d2 v +
      blockBilin G c.p_star c.d1 c.d2 X_B Y_notR u v at hB_XB_sp
    obtain ⟨arg2, harg2_def⟩ :
        ∃ a2, a2 = 1 + (-(q * η) / (1 - q)) / (c.M : Rat) + δ_row / (b * (1 - q)) := ⟨_, rfl⟩
    have hB2 : blockBilin G c.p_star c.d1 c.d2 X_B Y_notR u v =
        b * (1 - q) * arg2 * normPow c.d2 v := by
      rw [harg2_def]
      exact rat_blue_arg2_eq (by grind only) (by grind only) (by grind only) hB_XB_sp
    have hle2 : b * (1 - q) * posPart arg2 * normPow c.d2 v ≤
        sumFinRat N (fun y =>
          if Y_notR y then v y ^ (c.d2 - 1) * posPart (colScore G c.p_star c.d1 X_B u_B y) else 0) := by
      have hraw : blockBilin G c.p_star c.d1 c.d2 X_B Y_notR u v ≤
          sumFinRat N (fun y =>
            if Y_notR y then v y ^ (c.d2 - 1) * posPart (colScore G c.p_star c.d1 X_B u_B y) else 0) := by
        rw [blockBilin_eq_sum_col]
        apply sumFinRat_le; intro y
        cases Y_notR y
        · simp
        · simp only [↓reduceIte, hcol_uB y]
          exact rat_mul_le_mul_left (le_posPart _) (rat_pow_nonneg (hv.1 y) _)
      have hrhs_nn : 0 ≤ sumFinRat N (fun y =>
          if Y_notR y then v y ^ (c.d2 - 1) * posPart (colScore G c.p_star c.d1 X_B u_B y) else 0) :=
        sumFinRat_nonneg (fun y => by
          split
          · exact Rat.mul_nonneg (rat_pow_nonneg (hv.1 y) _) (posPart_nonneg _)
          · grind only)
      have hp := posPart_mono hraw
      rw [posPart_of_nonneg hrhs_nn, hB2] at hp
      have hfac_nn : 0 ≤ b * (1 - q) * normPow c.d2 v :=
        Rat.mul_nonneg (Rat.mul_nonneg hb_nn (by grind only)) (by grind only)
      have hid1 : b * (1 - q) * arg2 * normPow c.d2 v = (b * (1 - q) * normPow c.d2 v) * arg2 := by grind only
      have hid2 : b * (1 - q) * posPart arg2 * normPow c.d2 v =
          (b * (1 - q) * normPow c.d2 v) * posPart arg2 := by grind only
      rw [hid1, posPart_mul_nonneg hfac_nn, ← hid2] at hp
      exact hp
    have hlhs2_nn : 0 ≤ b * (1 - q) * posPart arg2 * normPow c.d2 v :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hb_nn (by grind only)) (posPart_nonneg _))
        (by grind only)
    have hp2 := Rat.le_trans (rat_pow_le_pow hlhs2_nn hle2 c.d2) hh2
    rw [h1qV, rat_mul_pow, rat_mul_pow, rat_mul_pow, rat_mul_pow,
        Rat.mul_comm ((1 - q) ^ (c.d2 - 1) * normPow c.d2 v ^ (c.d2 - 1)) _] at hp2
    have h1qV_pow_pos : 0 < (1 - q) ^ (c.d2 - 1) * normPow c.d2 v ^ (c.d2 - 1) :=
      Rat.mul_pos (rat_pow_pos h1mq_pos _) (rat_pow_pos hV_pos _)
    have hdiv := (rat_div_le_iff h1qV_pow_pos).mpr hp2
    have hqp := rat_pow_pred_mul (1 - q) (by omega : 1 ≤ c.d2)
    have hVp := rat_pow_pred_mul (normPow c.d2 v) (by omega : 1 ≤ c.d2)
    have h1qp_ne : (1 - q) ^ (c.d2 - 1) ≠ 0 := by
      have := rat_pow_pos h1mq_pos (c.d2 - 1)
      grind only
    have hVp_ne : normPow c.d2 v ^ (c.d2 - 1) ≠ 0 := by
      have := rat_pow_pos hV_pos (c.d2 - 1)
      grind only
    have hrew2 : (b ^ c.d2 * (1 - q) ^ c.d2 * posPart arg2 ^ c.d2 * normPow c.d2 v ^ c.d2) /
        ((1 - q) ^ (c.d2 - 1) * normPow c.d2 v ^ (c.d2 - 1)) =
        b ^ c.d2 * (1 - q) * posPart arg2 ^ c.d2 * normPow c.d2 v := by
      rw [hqp, hVp]
      exact rat_cancel_pow_pred h1qp_ne hVp_ne
    rw [hrew2] at hdiv
    let A2 := 1 + (-(q * η) / (1 - q)) / (c.M : Rat)
    have hA2_le1 : A2 ≤ 1 := by
      dsimp only [A2]
      have hqη_nn : 0 ≤ q * η := Rat.mul_nonneg (by grind only) hη_nn
      have h1 : 0 ≤ ((q * η) / (1 - q)) / (c.M : Rat) :=
        rat_div_nonneg (rat_div_nonneg hqη_nn h1mq_pos) hM_pos
      have hneg : (-(q * η) / (1 - q)) / (c.M : Rat) = -(((q * η) / (1 - q)) / (c.M : Rat)) := by grind only
      grind only
    have hb1q_pos : 0 < b * (1 - q) := Rat.mul_pos hb_pos h1mq_pos
    have harg2_ge : A2 - ε0 / (b * (1 - q)) ≤ arg2 := by
      rw [harg2_def]; dsimp only [A2]
      have hd := rat_div_le_div_right hδ_lo hb1q_pos
      have hneg : (-ε0) / (b * (1 - q)) = -(ε0 / (b * (1 - q))) := by grind only
      grind only
    have hp_mono := rat_pow_le_pow (posPart_nonneg _) (posPart_mono harg2_ge) c.d2
    have hlip := posPart_pow_sub_le hA2_le1
      (rat_div_nonneg hε0_nn hb1q_pos) c.d2
    have hfA2 : posPart A2 ^ c.d2 = fApprox c.M (-(q * η) / (1 - q)) := rfl
    rw [hfA2] at hlip
    have hdiff_le : fApprox c.M (-(q * η) / (1 - q)) - posPart arg2 ^ c.d2 ≤
        (c.d2 : Rat) * (ε0 / (b * (1 - q))) := by grind only
    have hm_1q := rat_mul_le_mul_left hdiff_le (by grind only : 0 ≤ 1 - q)
    have hcancel_1q : (1 - q) * ((c.d2 : Rat) * (ε0 / (b * (1 - q)))) = ((c.M : Rat) * ε0) / b := by
      rw [← hM_eq_d2]
      exact rat_cancel_1q (by grind only) (by grind only)
    rw [hcancel_1q] at hm_1q
    have hsub_eps : (1 - q) * fApprox c.M (-(q * η) / (1 - q)) - epsBlue ≤
        (1 - q) * posPart arg2 ^ c.d2 := by grind only
    have hm_bV := rat_mul_le_mul_right
      (rat_mul_le_mul_left hsub_eps (rat_pow_nonneg hb_nn c.d2))
      (by grind only : 0 ≤ normPow c.d2 v)
    have hsimp : b ^ c.d2 * ((1 - q) * posPart arg2 ^ c.d2) * normPow c.d2 v =
        b ^ c.d2 * (1 - q) * posPart arg2 ^ c.d2 * normPow c.d2 v := by grind only
    rw [hsimp] at hm_bV
    exact Rat.le_trans hm_bV hdiv
  -- Combine `hblk1` and `hblk2`:
  have hchord := chord_convex_fApprox (M := c.M) (by omega)
    (q' := c.p_star) (q := q) (by grind only) (by grind only) hq_lt1 η
  have hphi_ge1 := phi_fApprox_ge_one (M := c.M) (by omega) (by grind only) hp1 η
  have hphi_def : c.p_star * fApprox c.M η +
      (1 - c.p_star) * fApprox c.M (-(c.p_star * η) / (1 - c.p_star)) =
      phiApprox c.M c.p_star η := rfl
  rw [hphi_def] at hchord hphi_ge1
  have hphi_scale : (1 - epsBlue) * phiApprox c.M c.p_star η ≤
      q * fApprox c.M η + ((1 - q) * fApprox c.M (-(q * η) / (1 - q)) - epsBlue) := by
    have hm := rat_mul_le_mul_left hphi_ge1 (by unfold epsBlue; grind only : 0 ≤ epsBlue)
    grind only
  let v_B := optColProfile G c.p_star c.d1 X_B Y u_B
  have hsum_vB : b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) * normPow c.d2 v ≤
      normPow c.d2 v_B := by
    dsimp only [v_B]
    rw [hnorm_vB_split]
    have hm := rat_mul_le_mul_right
      (rat_mul_le_mul_left hphi_scale (rat_pow_nonneg hb_nn c.d2))
      (by grind only : 0 ≤ normPow c.d2 v)
    have hdist : b ^ c.d2 * (q * fApprox c.M η + ((1 - q) * fApprox c.M (-(q * η) / (1 - q)) - epsBlue)) *
        normPow c.d2 v =
        b ^ c.d2 * q * fApprox c.M η * normPow c.d2 v +
        b ^ c.d2 * ((1 - q) * fApprox c.M (-(q * η) / (1 - q)) - epsBlue) * normPow c.d2 v := by grind only
    rw [hdist] at hm
    have hadd : b ^ c.d2 * q * fApprox c.M η * normPow c.d2 v +
        b ^ c.d2 * ((1 - q) * fApprox c.M (-(q * η) / (1 - q)) - epsBlue) * normPow c.d2 v ≤
        sumFinRat N (fun y => if Y_R y then posPart (colScore G c.p_star c.d1 X_B u_B y) ^ c.d2 else 0) +
        sumFinRat N (fun y => if Y_notR y then posPart (colScore G c.p_star c.d1 X_B u_B y) ^ c.d2 else 0) :=
      by grind only
    exact Rat.le_trans hm hadd
  have hphi_pos : 0 < (1 - epsBlue) * phiApprox c.M c.p_star η := by
    have heps1 : 0 < 1 - epsBlue := by unfold epsBlue; grind only
    exact Rat.mul_pos heps1 (by grind only : 0 < phiApprox c.M c.p_star η)
  have hvB_pos : 0 < normPow c.d2 v_B := by
    have hpos_lhs := Rat.mul_pos (Rat.mul_pos (rat_pow_pos hb_pos c.d2) hphi_pos) hV_pos
    grind only
  obtain ⟨hvB_prof, heq_vB⟩ := optColProfile_xiVal_eq G c.p_star hd2 X_B Y huB_prof hvB_pos
  have hV_opt_eq : normPow c.d2 (optColProfile G c.p_star c.d1 X Y u) = normPow c.d2 v := by rw [← hv_eq]
  obtain ⟨_, heq_col⟩ := optColProfile_xiVal_eq G c.p_star hd2 X Y hu (by rw [hV_opt_eq]; exact hV_pos)
  rw [← hv_eq, ← hPhi_def] at heq_col
  have hp_vB := rat_pow_le_pow
    (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg hb_nn c.d2) (by grind only)) (by grind only))
    hsum_vB c.d1
  change (b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) * normPow c.d2 v) ^ c.d1 ≤
    normPow c.d2 (optColProfile G c.p_star c.d1 X_B Y u_B) ^ c.d1 at hp_vB
  rw [rat_mul_pow, rat_mul_pow, ← rat_pow_mul b c.d2 c.d1, Nat.mul_comm c.d2 c.d1,
      ← heq_vB, ← heq_col] at hp_vB
  have huB_norm : normPow c.d1 u_B = b * normPow c.d1 u := hUS_B_eq
  rw [huB_norm, rat_mul_pow b (normPow c.d1 u) (c.d2 * (c.d1 - 1))] at hp_vB
  have he1 := exp_split_d1 (d1 := c.d1) (d2 := c.d2) (by omega)
  have hbp : b ^ (c.d1 * c.d2) = b ^ (c.d2 * (c.d1 - 1)) * b ^ c.d2 := by
    conv => lhs; rw [he1]
    exact rat_pow_add _ _ _
  rw [hbp] at hp_vB
  have hbU_pos : 0 < b ^ (c.d2 * (c.d1 - 1)) * normPow c.d1 u ^ (c.d2 * (c.d1 - 1)) :=
    Rat.mul_pos (rat_pow_pos hb_pos _) (rat_pow_pos hU_pos _)
  have hxi_vB_ge : b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1 * Phi ≤
      xiVal G c.p_star c.d1 c.d2 X_B Y u_B v_B := by
    apply rat_le_of_mul_le_mul_right hbU_pos
    change (b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1 * Phi) *
        (b ^ (c.d2 * (c.d1 - 1)) * normPow c.d1 u ^ (c.d2 * (c.d1 - 1))) ≤
      xiVal G c.p_star c.d1 c.d2 X_B Y u_B (optColProfile G c.p_star c.d1 X_B Y u_B) *
        (b ^ (c.d2 * (c.d1 - 1)) * normPow c.d1 u ^ (c.d2 * (c.d1 - 1)))
    have hassoc : (b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1 * Phi) *
        (b ^ (c.d2 * (c.d1 - 1)) * normPow c.d1 u ^ (c.d2 * (c.d1 - 1))) =
        (b ^ (c.d2 * (c.d1 - 1)) * b ^ c.d2) *
        ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1 *
        (Phi * normPow c.d1 u ^ (c.d2 * (c.d1 - 1))) := by grind only
    rw [hassoc]; exact hp_vB
  have hxi_vB_lt : xiVal G c.p_star c.d1 c.d2 X_B Y u_B v_B < c.mu ^ c.d2 * Phi :=
    Classical.byContradiction fun hge => hNoBlue ⟨u_B, v_B, huB_prof, hvB_prof, by grind only⟩
  have hm_lt : Phi * (b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1) <
      Phi * c.mu ^ c.d2 := by grind only
  exact rat_lt_of_mul_lt_mul_left (by grind only : 0 ≤ Phi) hm_lt

/-- **Claim 5.1 (`claim_5_1_pivot_dichotomy`, Kim–Liu Section 5):**
    For any certified `c : KappaCert`, coloring `G : SimpleGraph N`, disjoint masks `X, Y`,
    and `target ≥ |Y| ^ c.d1` with `HasPotentialAtLeast G c.p_star c.d1 c.d2 X Y target`,
    there exists a pivot `v ∈ X` such that EITHER the Blue step keeps fraction `c.mu ^ c.d2`
    OR the Red step keeps fraction `c.lam ^ c.d1`! -/
theorem claim_5_1_pivot_dichotomy {N : Nat} (c : KappaCert) (G : SimpleGraph N)
    {X Y : Fin N → Bool} (_hdisj : DisjointMask X Y)
    {target : Rat} (htarget_Y : ((maskCard Y : Nat) : Rat) ^ c.d1 ≤ target)
    (hpot : HasPotentialAtLeast G c.p_star c.d1 c.d2 X Y target) :
    ∃ v : Fin N, X v = true ∧
      (HasPotentialAtLeast G c.p_star c.d1 c.d2 (blueNbrMask G X v) Y (c.mu ^ c.d2 * target) ∨
       HasPotentialAtLeast G c.p_star c.d1 c.d2 (redNbrMask G X v) (redPageMask G Y v) (c.lam ^ c.d1 * target)) := by
  have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
  have hd2 : 2 ≤ c.d2 := kappaCert_d2_ge_two c
  have hM_nat : 2 ≤ c.M := kappaCert_M_ge_two c
  have hM_eq_d2 : c.M = c.d2 := rfl
  have hp0 : 0 < c.p_star := c.p_star_pos
  have hp1 : c.p_star < 1 := c.p_star_lt_one
  have hlam0 : 0 < c.lam := c.h_param.2.2.2.2.1
  have hrlam0 : 0 < c.r_lam := c.h_param.2.2.2.2.2
  have hpot_copy := hpot
  obtain ⟨u_w, v_w, hu_w, hv_w, _⟩ := hpot_copy
  have hX_card : 1 ≤ maskCard X := maskCard_pos_of_isProfile (by omega) hu_w
  have hY_card : 1 ≤ maskCard Y := maskCard_pos_of_isProfile (by omega) hv_w
  have htarget_pos : 0 < target := by
    have hY1 : (1 : Rat) ≤ ((maskCard Y : Nat) : Rat) := by exact_mod_cast hY_card
    have hYp : (1 : Rat) ≤ ((maskCard Y : Nat) : Rat) ^ c.d1 := by
      have h := rat_pow_le_pow (by grind only) hY1 c.d1
      rw [rat_one_pow] at h; exact h
    grind only
  obtain ⟨b_min, ε0, hbmin_pos, hε0_pos, hε0_le1, hMε_bmin, hMε_rlam, hbmin_bound⟩ :=
    claim_5_1_choose_eps0 c hX_card
  obtain ⟨u, v, hu, hv, hv_eq, hPhi_ge, hstat⟩ :=
    sinkhorn_stationary_exists G hp0 hd1 hd2 X Y htarget_pos hε0_pos hε0_le1 hpot
  obtain ⟨Phi, hPhi_def⟩ : ∃ P, P = xiVal G c.p_star c.d1 c.d2 X Y u v := ⟨_, rfl⟩
  rw [← hPhi_def] at hPhi_ge
  have hPhi_Y : ((maskCard Y : Nat) : Rat) ^ c.d1 ≤ Phi := Rat.le_trans htarget_Y hPhi_ge
  have hPhi_pos : 0 < Phi := by grind only
  obtain ⟨v_piv, hXv, huv_pos, hq_gt⟩ := colOpt_exists_pivot G c.p_star hd1 hd2 X Y hu hv hv_eq
  refine ⟨v_piv, hXv, ?_⟩
  exact Classical.byContradiction fun hneither => by
    have hNoBlue : ¬ HasPotentialAtLeast G c.p_star c.d1 c.d2 (blueNbrMask G X v_piv) Y
        (c.mu ^ c.d2 * Phi) := fun h =>
      hneither (Or.inl (hasPotentialAtLeast_mono
        (rat_mul_le_mul_left hPhi_ge (rat_pow_nonneg (by have := c.h_param.2.2.1; grind only) c.d2)) h))
    have hNoRed : ¬ HasPotentialAtLeast G c.p_star c.d1 c.d2 (redNbrMask G X v_piv)
        (redPageMask G Y v_piv) (c.lam ^ c.d1 * Phi) := fun h =>
      hneither (Or.inr (hasPotentialAtLeast_mono
        (rat_mul_le_mul_left hPhi_ge (rat_pow_nonneg (by grind only) c.d1)) h))
    let X_B := blueNbrMask G X v_piv
    let X_R := redNbrMask G X v_piv
    let S_red : Fin N → Bool := fun x => X x && !X_B x
    let Y_R := redPageMask G Y v_piv
    let Y_notR : Fin N → Bool := fun y => Y y && !Y_R y
    have hXB_sub : SubMask X_B X := fun x hx => by
      dsimp only [X_B, blueNbrMask] at hx; simp only [Bool.and_eq_true] at hx; exact hx.1.1
    have hYR_sub : SubMask Y_R Y := fun y hy => by
      dsimp only [Y_R, redPageMask] at hy; simp only [Bool.and_eq_true] at hy; exact hy.1
    have hS_split : ∀ x : Fin N, S_red x = true ↔ (x = v_piv ∨ X_R x = true) := by
      intro x; dsimp only [S_red, X_B, X_R, blueNbrMask, redNbrMask]
      by_cases hxp : x = v_piv
      · subst hxp; simp [hXv, G.loopless]
      · cases X x <;> cases G.adj v_piv x <;> simp [hxp]
    have hXR_not_piv : X_R v_piv = false := by
      dsimp only [X_R, redNbrMask]; simp [G.loopless]
    have hjoin_YR : ∀ y : Fin N, Y_R y = true → G.adj v_piv y = true := by
      intro y hy; dsimp only [Y_R, redPageMask] at hy; simp only [Bool.and_eq_true] at hy; exact hy.2
    have hU_pos : 0 < normPow c.d1 u := hu.2.2
    have hV_pos : 0 < normPow c.d2 v := hv.2.2
    have hU_ne : normPow c.d1 u ≠ 0 := by grind only
    have hV_ne : normPow c.d2 v ≠ 0 := by grind only
    have hB_eq_V : blockBilin G c.p_star c.d1 c.d2 X Y u v = normPow c.d2 v := by
      rw [hv_eq]
      have hb := optColProfile_exact_balance G c.p_star c.d1 hd2 X Y Y (fun _ h => h) u
      have hrest : normPow c.d2 (restrictProfile Y (optColProfile G c.p_star c.d1 X Y u)) =
          normPow c.d2 (optColProfile G c.p_star c.d1 X Y u) := by
        rw [normPow_restrict_eq (by omega)]; unfold normPow
        apply sumFinRat_congr; intro y; unfold optColProfile
        cases Y y
        · simp [rat_zero_pow (by omega : 1 ≤ c.d2)]
        · simp
      rw [hrest] at hb; rw [← hv_eq] at hb ⊢; exact hb
    have hBYR_X_eq : blockBilin G c.p_star c.d1 c.d2 X Y_R u v = normPow c.d2 (restrictProfile Y_R v) := by
      rw [hv_eq]
      have hb := optColProfile_exact_balance G c.p_star c.d1 hd2 X Y Y_R hYR_sub u
      rw [← hv_eq] at hb ⊢; exact hb
    obtain ⟨b, hb_def⟩ : ∃ b0, b0 = normPow c.d1 (restrictProfile X_B u) / normPow c.d1 u := ⟨_, rfl⟩
    obtain ⟨q, hq_def⟩ : ∃ q0, q0 = normPow c.d2 (restrictProfile Y_R v) / normPow c.d2 v := ⟨_, rfl⟩
    obtain ⟨c_BR, hcBR_def⟩ : ∃ c0, c0 = blockBilin G c.p_star c.d1 c.d2 X_B Y_R u v / normPow c.d2 v := ⟨_, rfl⟩
    have hb_nn : 0 ≤ b := by
      rw [hb_def]; exact rat_div_nonneg (normPow_nonneg (restrictProfile_nonneg X_B hu.1)) hU_pos
    have hq_gt_p : c.p_star < q := by
      rw [hq_def, rat_lt_div_iff hV_pos]; exact hq_gt
    have hq_pos : 0 < q := by grind only
    have hYR_pos : 0 < normPow c.d2 (restrictProfile Y_R v) := by
      have := Rat.mul_pos hp0 hV_pos
      grind only
    have hXXB : (fun x => X x && X_B x) = X_B := by
      funext x; cases h1 : X_B x
      · simp
      · simp [hXB_sub x h1]
    have hU_split := normPow_split (by omega) hu X_B
    rw [hXXB] at hU_split
    change normPow c.d1 u =
      normPow c.d1 (restrictProfile X_B u) + normPow c.d1 (restrictProfile S_red u) at hU_split
    have hUS_red_pos : 0 < normPow c.d1 (restrictProfile S_red u) := by
      have hsingle : sumFinRat N (fun x => if x = v_piv then restrictProfile S_red u v_piv ^ c.d1 else 0) ≤
          normPow c.d1 (restrictProfile S_red u) := by
        unfold normPow; apply sumFinRat_le; intro x
        by_cases hx : x = v_piv
        · subst hx; simp only [↓reduceIte]; exact Rat.le_refl
        · simp only [hx, ↓reduceIte]; exact rat_pow_nonneg (restrictProfile_nonneg S_red hu.1 x) c.d1
      rw [sumFinRat_single] at hsingle
      have hSv : S_red v_piv = true := (hS_split v_piv).mpr (Or.inl rfl)
      have hrv : restrictProfile S_red u v_piv = u v_piv := by unfold restrictProfile; simp [hSv]
      rw [hrv] at hsingle
      have := rat_pow_pos huv_pos c.d1
      grind only
    have hUS_B_eq : normPow c.d1 (restrictProfile X_B u) = b * normPow c.d1 u := by
      rw [hb_def]; exact (rat_div_mul_cancel hU_ne).symm
    have h1mb_eq : normPow c.d1 (restrictProfile S_red u) / normPow c.d1 u = 1 - b := by
      rw [hUS_B_eq] at hU_split; grind only
    have hb_lt1 : b < 1 := by
      have := rat_div_pos hUS_red_pos hU_pos
      grind only
    have h1mb_pos : 0 < 1 - b := by grind only
    have hqV_eq : normPow c.d2 (restrictProfile Y_R v) = q * normPow c.d2 v := by
      rw [hq_def]; exact (rat_div_mul_cancel hV_ne).symm
    have hBYR_XB_eq : blockBilin G c.p_star c.d1 c.d2 X_B Y_R u v = c_BR * normPow c.d2 v := by
      rw [hcBR_def]; exact (rat_div_mul_cancel hV_ne).symm
    have hB_YR_split := blockBilin_split_left G c.p_star c.d1 c.d2 X X_B Y_R u v
    rw [hXXB, hBYR_X_eq] at hB_YR_split
    change normPow c.d2 (restrictProfile Y_R v) =
      blockBilin G c.p_star c.d1 c.d2 X_B Y_R u v +
      blockBilin G c.p_star c.d1 c.d2 S_red Y_R u v at hB_YR_split
    have hc_SR_eq : blockBilin G c.p_star c.d1 c.d2 S_red Y_R u v / normPow c.d2 v = q - c_BR := by
      rw [hqV_eq, hBYR_XB_eq] at hB_YR_split
      grind only
    have hRed_master : (1 - b) ^ c.d2 * q ^ c.d1 *
        posPart ((q - c_BR) / ((1 - b) * q)) ^ (c.d1 * c.d2) ≤ (c.r_lam + epsPiv) ^ c.d2 := by
      have hB_pos : 0 < blockBilin G c.p_star c.d1 c.d2 X Y u v := by rw [hB_eq_V]; exact hV_pos
      obtain ⟨huS_prof, hvR_prof, h1blk⟩ :=
        one_block_reweight_eq G c.p_star hd1 hd2 hu hv hB_pos hUS_red_pos hYR_pos
      rw [hB_eq_V, h1mb_eq, ← hq_def, hc_SR_eq, ← hPhi_def] at h1blk
      have hpiv_up := pivot_deletion_red_upper G hp0 hp1 hd1 hd2 hYR_sub hS_split hXR_not_piv hjoin_YR
        hlam0 hrlam0 (by unfold epsPiv; grind only) c.lam_d1_le_rlam_d2 c.one_sub_pstar_d1_le_epsPiv
        hPhi_Y hNoRed huS_prof hvR_prof
      rw [h1blk] at hpiv_up
      exact rat_le_of_mul_le_mul_right hPhi_pos hpiv_up
    have hb_ge_bmin : b_min ≤ b := by
      apply hbmin_bound b q c_BR hb_nn hb_lt1 hq_gt_p hRed_master
      intro hcBR_pos
      have hPhi_Y_xi : ((maskCard Y : Nat) : Rat) ^ c.d1 ≤ xiVal G c.p_star c.d1 c.d2 X Y u v := by
        rw [← hPhi_def]; exact hPhi_Y
      have hblk := block_contrib_le_weight_card G hp0 hd1 hd2 hXB_sub hYR_sub hu hv hv_eq hPhi_Y_xi
        (by rw [← hcBR_def]; grind only)
      rw [← hcBR_def, ← hb_def] at hblk
      exact hblk
    have hb_pos : 0 < b := by grind only
    have hUS_B_pos : 0 < normPow c.d1 (restrictProfile X_B u) := by
      have := Rat.mul_pos hb_pos hU_pos
      grind only
    have hstat_XB := hstat X_B hXB_sub
    rw [hB_eq_V, ← hb_def] at hstat_XB
    obtain ⟨δ_row, hδ_def0⟩ : ∃ d0, d0 = blockBilin G c.p_star c.d1 c.d2 X_B Y u v / normPow c.d2 v - b := ⟨_, rfl⟩
    have hδ_div : blockBilin G c.p_star c.d1 c.d2 X_B Y u v / normPow c.d2 v = b + δ_row := by grind only
    have hBXB_eq : blockBilin G c.p_star c.d1 c.d2 X_B Y u v = (b + δ_row) * normPow c.d2 v := by
      rw [← hδ_div]; exact (rat_div_mul_cancel hV_ne).symm
    have hδ_lo : -ε0 ≤ δ_row := by grind only
    have hδ_hi : δ_row ≤ ε0 := by grind only
    have hMε_div_b : ((c.M : Rat) * ε0) / b ≤ epsBlue := by
      rw [rat_div_le_iff hb_pos]
      have h2 : b_min * epsBlue ≤ b * epsBlue :=
        rat_mul_le_mul_right hb_ge_bmin (by unfold epsBlue; grind only)
      grind only
    have hBlue_at_zero := claim_5_1_blue_one_block c G hu hv hB_eq_V hUS_B_pos
      hb_def hPhi_def hPhi_pos hε0_pos hδ_div hδ_lo hMε_div_b hNoBlue
    have hYYR : (fun y => Y y && Y_R y) = Y_R := by
      funext y; cases h1 : Y_R y
      · simp
      · simp [hYR_sub y h1]
    have hV_sp := normPow_split (by omega) hv Y_R
    rw [hYYR] at hV_sp
    change normPow c.d2 v =
      normPow c.d2 (restrictProfile Y_R v) + normPow c.d2 (restrictProfile Y_notR v) at hV_sp
    have hq_le1 : q ≤ 1 := by
      rw [hq_def, rat_div_le_iff hV_pos]
      have h2_nn : 0 ≤ normPow c.d2 (restrictProfile Y_notR v) :=
        normPow_nonneg (restrictProfile_nonneg Y_notR hv.1)
      grind only
    -- 3 exhaustive cases on `(c_BR, q)`:
    by_cases hcBR_le_bq : c_BR ≤ b * q
    · have hRed_zero : (1 - b) ^ c.d2 * c.p_star ^ c.d1 *
          fApprox c.M (-(b * 0) / (1 - b)) ^ c.d1 ≤ (c.r_lam + epsPiv) ^ c.d2 := by
        rw [fApprox_neg_zero c.M b, rat_one_pow]
        have h1 : 1 ≤ (q - c_BR) / ((1 - b) * q) := by
          rw [rat_le_div_iff (Rat.mul_pos h1mb_pos hq_pos)]
          grind only
        have hpm : (1 : Rat) ≤ posPart ((q - c_BR) / ((1 - b) * q)) := by
          have hm := posPart_mono h1
          rw [posPart_of_nonneg (by grind only : (0 : Rat) ≤ 1)] at hm
          exact hm
        have hp1 := rat_pow_le_pow (by grind only : (0 : Rat) ≤ 1) hpm (c.d1 * c.d2)
        rw [rat_one_pow] at hp1
        have hqp : c.p_star ^ c.d1 ≤ q ^ c.d1 := rat_pow_le_pow (by grind only) (by grind only) c.d1
        have hm1 := rat_mul_le_mul_left hqp (rat_pow_nonneg (by grind only : 0 ≤ 1 - b) c.d2)
        have hm2 := rat_mul_le_mul hm1 hp1
          (Rat.mul_nonneg (rat_pow_nonneg (by grind only) c.d2) (rat_pow_nonneg (by grind only) c.d1))
          (rat_pow_nonneg (posPart_nonneg _) _)
        exact Rat.le_trans (by grind only) hRed_master
      exact kappaCert_refutes_both_fail c hb_pos hb_lt1 (by grind only) hBlue_at_zero hRed_zero
    · by_cases hq_eq1 : q = 1
      · by_cases hRed0_direct : (1 - b) ^ c.d2 * c.p_star ^ c.d1 ≤ (c.r_lam + epsPiv) ^ c.d2
        · have hRed_zero : (1 - b) ^ c.d2 * c.p_star ^ c.d1 *
              fApprox c.M (-(b * 0) / (1 - b)) ^ c.d1 ≤ (c.r_lam + epsPiv) ^ c.d2 := by
            rw [fApprox_neg_zero c.M b, rat_one_pow]; grind only
          exact kappaCert_refutes_both_fail c hb_pos hb_lt1 (by grind only) hBlue_at_zero hRed_zero
        · have h1mb_gt_rlam : c.r_lam < 1 - b := by
            have hp_le1 : c.p_star ^ c.d1 ≤ 1 := rat_pow_le_one (by grind only) (by grind only) c.d1
            have hm := rat_mul_le_mul_left hp_le1 (rat_pow_nonneg (by grind only : 0 ≤ 1 - b) c.d2)
            have hpow_gt : (c.r_lam + epsPiv) ^ c.d2 < (1 - b) ^ c.d2 := by grind only
            have hbase_gt := rat_lt_of_pow_lt_pow
              (by unfold epsPiv; grind only : 0 ≤ c.r_lam + epsPiv)
              (by grind only : 0 ≤ 1 - b) hpow_gt
            have hepsP_pos : 0 < epsPiv := by unfold epsPiv; grind only
            grind only
          have hV_notR_z : normPow c.d2 (restrictProfile Y_notR v) = 0 := by
            rw [hqV_eq, hq_eq1] at hV_sp
            grind only
          have hv_notR_z : ∀ y, Y_notR y = true → v y = 0 := by
            intro y hy
            have hsingle : sumFinRat N (fun j => if j = y then restrictProfile Y_notR v y ^ c.d2 else 0) ≤
                normPow c.d2 (restrictProfile Y_notR v) := by
              unfold normPow; apply sumFinRat_le; intro j
              by_cases hj : j = y
              · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
              · simp only [hj, ↓reduceIte]; exact rat_pow_nonneg (restrictProfile_nonneg Y_notR hv.1 j) c.d2
            rw [sumFinRat_single, hV_notR_z] at hsingle
            have hpz : restrictProfile Y_notR v y ^ c.d2 = 0 := by
              have := rat_pow_nonneg (restrictProfile_nonneg Y_notR hv.1 y) c.d2
              grind only
            have hz := rat_eq_zero_of_pow_eq_zero (restrictProfile_nonneg Y_notR hv.1 y) hpz
            unfold restrictProfile at hz; simp [hy] at hz; exact hz
          have hB_notR_z : blockBilin G c.p_star c.d1 c.d2 X_B Y_notR u v = 0 := by
            rw [blockBilin_eq_sum_col]
            have h0 : (fun y : Fin N =>
                if Y_notR y then v y ^ (c.d2 - 1) * colScore G c.p_star c.d1 X_B u y else 0) =
                fun _ => 0 := by
              funext y; cases h1 : Y_notR y
              · simp
              · simp [hv_notR_z y h1, rat_zero_pow (by omega : 1 ≤ c.d2 - 1)]
            rw [h0, sumFinRat_const]; grind only
          have hB_XB_sp := blockBilin_split_right G c.p_star c.d1 c.d2 X_B Y Y_R u v
          rw [hYYR, hBXB_eq, hBYR_XB_eq, hB_notR_z] at hB_XB_sp
          change (b + δ_row) * normPow c.d2 v = c_BR * normPow c.d2 v + 0 at hB_XB_sp
          have hcBR_eq : c_BR = b + δ_row := by grind only
          rw [hq_eq1, rat_one_pow, hcBR_eq] at hRed_master
          have h1mb_ne : 1 - b ≠ 0 := by grind only
          have hratio_R : (1 - (b + δ_row)) / ((1 - b) * 1) = 1 - δ_row / (1 - b) :=
            rat_ratio_R_eq h1mb_ne
          rw [hratio_R] at hRed_master
          have hstep_R : 1 - ε0 / (1 - b) ≤ 1 - δ_row / (1 - b) := by
            have hd := rat_div_le_div_right hδ_hi h1mb_pos
            grind only
          have hp1_R := rat_pow_le_pow (posPart_nonneg _) (posPart_mono hstep_R) c.d2
          have hlip := posPart_pow_sub_le (A := 1) (δ := ε0 / (1 - b))
            (by grind only) (rat_div_nonneg (by grind only) h1mb_pos) c.d2
          rw [posPart_of_nonneg (by grind only : (0 : Rat) ≤ 1), rat_one_pow] at hlip
          have hMε_1mb : (c.d2 : Rat) * (ε0 / (1 - b)) ≤ 1 - c.p_star := by
            rw [← hM_eq_d2, rat_mul_div_assoc_eq, rat_div_le_iff h1mb_pos]
            have hm := rat_mul_le_mul_right (by grind only : c.r_lam ≤ 1 - b) (by grind only : 0 ≤ 1 - c.p_star)
            grind only
          have hpstar_le : c.p_star ≤ posPart (1 - δ_row / (1 - b)) ^ c.d2 := by grind only
          have hp_d1 := rat_pow_le_pow (by grind only) hpstar_le c.d1
          rw [← rat_pow_mul, Nat.mul_comm c.d2 c.d1] at hp_d1
          have hm := rat_mul_le_mul_left hp_d1 (rat_pow_nonneg (by grind only : 0 ≤ 1 - b) c.d2)
          have hsimp : (1 - b) ^ c.d2 * 1 * posPart (1 - δ_row / (1 - b)) ^ (c.d1 * c.d2) =
              (1 - b) ^ c.d2 * posPart (1 - δ_row / (1 - b)) ^ (c.d1 * c.d2) := by grind only
          rw [hsimp] at hRed_master
          grind only
      · -- Case 3: `0 < b < 1`, `c.p_star < q < 1`, `b * q < c_BR`:
        have hq_lt1 : q < 1 := by grind only
        have hcBR_gt_bq : b * q < c_BR := by grind only
        have hM_pos : (0 : Rat) < (c.M : Rat) := by exact_mod_cast (by omega : 0 < c.M)
        have hbq_pos : 0 < b * q := Rat.mul_pos hb_pos hq_pos
        obtain ⟨η, hη_def⟩ : ∃ e, e = ((c.M : Rat) * (c_BR - b * q)) / (b * q) := ⟨_, rfl⟩
        have hη_pos : 0 < η := by
          rw [hη_def]; exact rat_div_pos (Rat.mul_pos hM_pos (by grind only)) hbq_pos
        have hη_nn : 0 ≤ η := by grind only
        have hcBR_eta : c_BR = b * q * (1 + η / (c.M : Rat)) := by
          rw [hη_def]
          have hM_ne : (c.M : Rat) ≠ 0 := by grind only
          have hbq_ne : b * q ≠ 0 := by grind only
          exact rat_eta_recover hbq_ne hM_ne
        have hRed_eta : (1 - b) ^ c.d2 * c.p_star ^ c.d1 *
            fApprox c.M (-(b * η) / (1 - b)) ^ c.d1 ≤ (c.r_lam + epsPiv) ^ c.d2 := by
          have harg_R : (q - c_BR) / ((1 - b) * q) = 1 + (-(b * η) / (1 - b)) / (c.M : Rat) :=
            rat_red_arg_eq (by grind only) (by grind only) hcBR_eta
          have hf_eq : posPart ((q - c_BR) / ((1 - b) * q)) ^ (c.d1 * c.d2) =
              fApprox c.M (-(b * η) / (1 - b)) ^ c.d1 := by
            rw [harg_R, Nat.mul_comm c.d1 c.d2, rat_pow_mul]; rfl
          rw [hf_eq] at hRed_master
          have hqp : c.p_star ^ c.d1 ≤ q ^ c.d1 := rat_pow_le_pow (by grind only) (by grind only) c.d1
          have hm1 := rat_mul_le_mul_left hqp (rat_pow_nonneg (by grind only : 0 ≤ 1 - b) c.d2)
          have hm2 := rat_mul_le_mul_right hm1
            (rat_pow_nonneg (fApprox_nonneg c.M (-(b * η) / (1 - b))) c.d1)
          exact Rat.le_trans hm2 hRed_master
        have hε0_nn : 0 ≤ ε0 := by grind only
        have hBlue_eta := claim_5_1_blue_two_block c G hYR_sub hu hv hv_eq hUS_B_pos
          hb_pos hq_gt_p hq_lt1 hη_nn hPhi_def hPhi_pos hUS_B_eq hqV_eq hBYR_XB_eq hBXB_eq
          hcBR_eta hε0_nn hδ_lo hMε_div_b hNoBlue
        exact kappaCert_refutes_both_fail c hb_pos hb_lt1 hη_nn hBlue_eta hRed_eta

end KimLiuRamsey
