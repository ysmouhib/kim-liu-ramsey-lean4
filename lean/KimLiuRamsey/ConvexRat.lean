/-!
# KimLiuRamsey.ConvexRat

Pure-kernel (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms)
rational convex analysis and finite-sum library for the complete formalization of
Jaehoon Kim and Hong Liu, *"Reading books with weights improves Ramsey upper bounds"*
(`arXiv:2612.22375`, December 14, 2026).

Proves from first principles over `Rat`:
1. Exact rational order, division, power, and positive-part (`posPart`) lemmas.
2. Finite `Rat` sums (`sumFinRat`) and `Rat` products (`prodFinRat`), Fubini double-sum swap,
   and finite rational pigeonhole principles.
3. Bernoulli's inequality `(1 + x)^n ≥ 1 + n * x` and quadratic Bernoulli
   `(1 + x)^d ≥ 1 + d * x + x^2` (`d ≥ 2`, `1 + x ≥ 0`) for quantitative Sinkhorn stationarity.
4. General `n`-variable rational AM-GM (`am_gm_rat`), from which we derive:
   - Monotonicity of `f_m(u) = (1 + u / m)_+^m` in `m ≥ 1` (`f_m_mono`),
   - Two-block weighted integer-exponent Hölder inequality (`holder_two_rat`) and general
     `N`-point integer-exponent Hölder (`holder_fin_rat`),
   - Root-free rational power tangent inequalities (`power_tangent_ge_one`, `power_tangent_le_one`),
   - Root-free Minkowski/Jensen partition convexity (`pow_add_bound_of_pow_le` & `subadditive_partition_witness`),
   - Chord convexity (`chord_convex_mono`, Kim–Liu Eq. (12)).
-/

namespace KimLiuRamsey

/-! ## Section 1: Basic `Rat` Order, Division, and Power Helpers -/

theorem rat_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by grind
theorem rat_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by grind

theorem rat_mul_nonpos_of_nonneg_of_nonpos {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) :
    a * b ≤ 0 := by
  have h1 : 0 ≤ a * (-b) := Rat.mul_nonneg ha (by grind)
  grind

theorem rat_mul_le_mul_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  grind

theorem rat_mul_le_mul_left {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left hab hc

theorem rat_mul_lt_mul_left {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    c * a < c * b := by
  have h1 : 0 < c * (b - a) := Rat.mul_pos hc (by grind)
  grind

theorem rat_mul_lt_mul_right {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h1 : 0 < (b - a) * c := Rat.mul_pos (by grind) hc
  grind

theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ a * d := rat_mul_le_mul_left hcd ha
  have h2 : a * d ≤ b * d := rat_mul_le_mul_right hab hd
  grind

theorem rat_le_of_mul_le_mul_left {a b c : Rat} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  exact Classical.byContradiction fun hnot => by
    have hlt : b < a := by grind
    have hmul : c * b < c * a := rat_mul_lt_mul_left hlt hc
    grind

theorem rat_le_of_mul_le_mul_right {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  apply rat_le_of_mul_le_mul_left hc
  grind

theorem rat_lt_of_mul_lt_mul_left {a b c : Rat} (hc : 0 ≤ c) (h : c * a < c * b) :
    a < b := by
  exact Classical.byContradiction fun hnot => by
    have hle : b ≤ a := by grind
    have hmul : c * b ≤ c * a := rat_mul_le_mul_left hle hc
    grind

theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by grind
theorem rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  apply rat_le_of_mul_le_mul_right hb
  have hEq : (a / b) * b = a := by grind
  grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hb0 : b ≠ 0 := by grind
  have hEq : (a / b) * b = a := rat_div_mul_cancel hb0
  exact Classical.byContradiction fun hnot => by
    have hle : a / b ≤ 0 := by grind
    have hm : (a / b) * b ≤ 0 * b := rat_mul_le_mul_right hle (by grind)
    rw [hEq] at hm
    grind

theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hb0 : b ≠ 0 := by grind
  have hEq : (a / b) * b = a := rat_div_mul_cancel hb0
  constructor
  · intro h
    have hm : (a / b) * b ≤ c * b := rat_mul_le_mul_right h (by grind)
    rw [hEq] at hm; exact hm
  · intro h
    apply rat_le_of_mul_le_mul_right hb
    rw [hEq]; exact h

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hc0 : c ≠ 0 := by grind
  have hEq : (b / c) * c = b := rat_div_mul_cancel hc0
  constructor
  · intro h
    have hm : a * c ≤ (b / c) * c := rat_mul_le_mul_right h (by grind)
    rw [hEq] at hm; exact hm
  · intro h
    apply rat_le_of_mul_le_mul_right hc
    rw [hEq]; exact h

theorem rat_div_lt_iff {a b c : Rat} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have hb0 : b ≠ 0 := by grind
  have hEq : (a / b) * b = a := rat_div_mul_cancel hb0
  constructor
  · intro h
    have hm : (a / b) * b < c * b := rat_mul_lt_mul_right h hb
    rw [hEq] at hm; exact hm
  · intro h
    exact Classical.byContradiction fun hnot => by
      have hle : c ≤ a / b := by grind
      have hm : c * b ≤ (a / b) * b := rat_mul_le_mul_right hle (by grind)
      rw [hEq] at hm; grind

theorem rat_lt_div_iff {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have hc0 : c ≠ 0 := by grind
  have hEq : (b / c) * c = b := rat_div_mul_cancel hc0
  constructor
  · intro h
    have hm : a * c < (b / c) * c := rat_mul_lt_mul_right h hc
    rw [hEq] at hm; exact hm
  · intro h
    exact Classical.byContradiction fun hnot => by
      have hle : b / c ≤ a := by grind
      have hm : (b / c) * c ≤ a * c := rat_mul_le_mul_right hle (by grind)
      rw [hEq] at hm; grind

theorem rat_div_le_div_right {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [rat_div_le_iff hc]
  have hc0 : c ≠ 0 := by grind
  rw [rat_div_mul_cancel hc0]
  exact hab

/-! ### Rational Powers -/

theorem rat_pow_nonneg {a : Rat} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by rw [Rat.pow_succ]; exact Rat.mul_nonneg (rat_pow_nonneg ha n) ha

theorem rat_pow_pos {a : Rat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by rw [Rat.pow_succ]; exact Rat.mul_pos (rat_pow_pos ha n) ha

theorem rat_pow_le_pow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; grind
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    exact rat_mul_le_mul (rat_pow_le_pow ha hab n) hab (rat_pow_nonneg ha n) (by grind)

theorem rat_pow_lt_pow {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    ∀ {n : Nat}, 1 ≤ n → a ^ n < b ^ n
  | 0, h => by omega
  | 1, _ => by
    rw [Rat.pow_succ, Rat.pow_zero, Rat.pow_succ, Rat.pow_zero]
    grind
  | n + 2, _ => by
    have ih := rat_pow_lt_pow ha hab (n := n + 1) (by omega)
    rw [Rat.pow_succ a (n + 1), Rat.pow_succ b (n + 1)]
    have h1 : a ^ (n + 1) * a ≤ a ^ (n + 1) * b :=
      rat_mul_le_mul_left (by grind) (rat_pow_nonneg ha (n + 1))
    have h2 : a ^ (n + 1) * b < b ^ (n + 1) * b :=
      rat_mul_lt_mul_right ih (by grind)
    grind

theorem rat_le_of_pow_le_pow {a b : Rat} {n : Nat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 1 ≤ n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  exact Classical.byContradiction fun hnot => by
    have hlt : b < a := by grind
    have hp : b ^ n < a ^ n := rat_pow_lt_pow hb hlt hn
    grind

theorem rat_lt_of_pow_lt_pow {a b : Rat} {n : Nat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ n < b ^ n) : a < b := by
  cases n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero] at h; grind
  | succ k =>
    exact Classical.byContradiction fun hnot => by
      have hle : b ≤ a := by grind
      have hp : b ^ (k + 1) ≤ a ^ (k + 1) := rat_pow_le_pow hb hle (k + 1)
      grind

theorem rat_pow_add (a : Rat) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, Rat.pow_zero]; grind
  | n + 1 => by
    rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, rat_pow_add a m n]
    grind

theorem rat_pow_mul (a : Rat) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | n + 1 => by
    rw [Nat.mul_succ, rat_pow_add, Rat.pow_succ, rat_pow_mul a m n]

theorem rat_mul_pow (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero]; grind
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow a b n]
    grind

theorem rat_pow_ne_zero {b : Rat} (hb : b ≠ 0) (n : Nat) : b ^ n ≠ 0 := by
  by_cases hpos : 0 < b
  · have hp := rat_pow_pos hpos n; grind
  · have hneg : 0 < -b := by grind
    have hp := rat_pow_pos hneg n
    have hsign : (-b) ^ n = (-1 : Rat) ^ n * b ^ n := by
      have : -b = (-1 : Rat) * b := by grind
      rw [this, rat_mul_pow]
    intro hz; rw [hz] at hsign; grind

theorem rat_div_pow (a b : Rat) (hb : b ≠ 0) : ∀ n : Nat, (a / b) ^ n = a ^ n / b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero]; grind
  | n + 1 => by
    have hbn : b ^ n ≠ 0 := rat_pow_ne_zero hb n
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_div_pow a b hb n]
    grind

theorem rat_one_pow : ∀ n : Nat, (1 : Rat) ^ n = 1
  | 0 => Rat.pow_zero 1
  | n + 1 => by rw [Rat.pow_succ, rat_one_pow n]; grind

theorem rat_pow_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : Nat) : a ^ n ≤ 1 := by
  have h := rat_pow_le_pow ha0 ha1 n
  rw [rat_one_pow] at h
  exact h

theorem rat_pow_anti_exp {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    a ^ n ≤ a ^ m := by
  have hEq : n = m + (n - m) := by omega
  rw [hEq, rat_pow_add]
  have h1 : a ^ (n - m) ≤ 1 := rat_pow_le_one ha0 ha1 (n - m)
  have h2 : a ^ m * a ^ (n - m) ≤ a ^ m * 1 := rat_mul_le_mul_left h1 (rat_pow_nonneg ha0 m)
  grind

/-! ### Positive Part `posPart` (`u_+ = max(u, 0)`) -/

def posPart (x : Rat) : Rat :=
  if 0 ≤ x then x else 0

theorem posPart_nonneg (x : Rat) : 0 ≤ posPart x := by
  unfold posPart
  split <;> grind

theorem le_posPart (x : Rat) : x ≤ posPart x := by
  unfold posPart
  split <;> grind

theorem posPart_of_nonneg {x : Rat} (h : 0 ≤ x) : posPart x = x := by
  unfold posPart
  split <;> grind

theorem posPart_of_le_zero {x : Rat} (h : x ≤ 0) : posPart x = 0 := by
  unfold posPart
  split <;> grind

theorem posPart_mono {x y : Rat} (h : x ≤ y) : posPart x ≤ posPart y := by
  unfold posPart
  split <;> split <;> grind

theorem posPart_mul_nonneg {c x : Rat} (hc : 0 ≤ c) : posPart (c * x) = c * posPart x := by
  by_cases hx : 0 ≤ x
  · rw [posPart_of_nonneg hx, posPart_of_nonneg (Rat.mul_nonneg hc hx)]
  · have hxle : x ≤ 0 := by grind
    have hcx : c * x ≤ 0 := rat_mul_nonpos_of_nonneg_of_nonpos hc hxle
    rw [posPart_of_le_zero hxle, posPart_of_le_zero hcx]
    grind

theorem posPart_sub_le {a b : Rat} (hb : 0 ≤ b) :
    posPart a - posPart (a - b) ≤ b := by
  unfold posPart
  split <;> split <;> grind

/-- Mean-value / Lipschitz bound on `u ↦ u_+^M` for `A ≤ 1` and `δ ≥ 0`:
    `posPart A ^ M - posPart (A - δ) ^ M ≤ M * δ`. -/
theorem posPart_pow_sub_le {A δ : Rat} (hA : A ≤ 1) (hδ : 0 ≤ δ) :
    ∀ M : Nat, posPart A ^ M - posPart (A - δ) ^ M ≤ (M : Rat) * δ
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; grind
  | M + 1 => by
    have ih := posPart_pow_sub_le hA hδ M
    rw [Rat.pow_succ, Rat.pow_succ]
    have hpA1 : posPart A ≤ 1 := by unfold posPart; split <;> grind
    have hpA0 : 0 ≤ posPart A := posPart_nonneg A
    have hpB0 : 0 ≤ posPart (A - δ) := posPart_nonneg (A - δ)
    have hpB1 : posPart (A - δ) ≤ 1 := by unfold posPart; split <;> grind
    have hpAM : posPart A ^ M ≤ 1 := rat_pow_le_one hpA0 hpA1 M
    -- `a^(M+1) - b^(M+1) = (a^M - b^M) * b + a^M * (a - b)`
    have hsplit : posPart A ^ M * posPart A - posPart (A - δ) ^ M * posPart (A - δ) =
        (posPart A ^ M - posPart (A - δ) ^ M) * posPart (A - δ) +
        posPart A ^ M * (posPart A - posPart (A - δ)) := by grind
    have hdiff_ge : posPart (A - δ) ≤ posPart A := posPart_mono (by grind)
    have hdiff_pow : posPart (A - δ) ^ M ≤ posPart A ^ M :=
      rat_pow_le_pow hpB0 hdiff_ge M
    have ht1 : (posPart A ^ M - posPart (A - δ) ^ M) * posPart (A - δ) ≤ (M : Rat) * δ := by
      have h1 : (posPart A ^ M - posPart (A - δ) ^ M) * posPart (A - δ) ≤
          (posPart A ^ M - posPart (A - δ) ^ M) * 1 :=
        rat_mul_le_mul_left hpB1 (by grind)
      grind
    have ht2 : posPart A ^ M * (posPart A - posPart (A - δ)) ≤ δ := by
      have hsub : posPart A - posPart (A - δ) ≤ δ := posPart_sub_le hδ
      have h1 : posPart A ^ M * (posPart A - posPart (A - δ)) ≤ 1 * δ :=
        rat_mul_le_mul hpAM hsub (rat_pow_nonneg hpA0 M) hδ
      grind
    have hcast : ((M + 1 : Nat) : Rat) = (M : Rat) + 1 := by exact_mod_cast rfl
    rw [hsplit, hcast]
    grind

/-! ## Section 2: Finite Sums and Products over `Fin N` (`Rat`) -/

def sumFinRat : (N : Nat) → (Fin N → Rat) → Rat
  | 0, _ => 0
  | n + 1, f =>
      sumFinRat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

def prodFinRat : (N : Nat) → (Fin N → Rat) → Rat
  | 0, _ => 1
  | n + 1, f =>
      prodFinRat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
      f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinRat_congr {N : Nat} {f g : Fin N → Rat} (h : ∀ i, f i = g i) :
    sumFinRat N f = sumFinRat N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinRat]
    rw [ih (fun i => h _), h _]

theorem prodFinRat_congr {N : Nat} {f g : Fin N → Rat} (h : ∀ i, f i = g i) :
    prodFinRat N f = prodFinRat N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [prodFinRat]
    rw [ih (fun i => h _), h _]

theorem sumFinRat_add (N : Nat) (f g : Fin N → Rat) :
    sumFinRat N (fun i => f i + g i) = sumFinRat N f + sumFinRat N g := by
  induction N with
  | zero => simp only [sumFinRat]; grind
  | succ k ih =>
    simp only [sumFinRat, ih]
    grind

theorem sumFinRat_sub (N : Nat) (f g : Fin N → Rat) :
    sumFinRat N (fun i => f i - g i) = sumFinRat N f - sumFinRat N g := by
  induction N with
  | zero => simp only [sumFinRat]; grind
  | succ k ih =>
    simp only [sumFinRat, ih]
    grind

theorem sumFinRat_mul_left (N : Nat) (c : Rat) (f : Fin N → Rat) :
    sumFinRat N (fun i => c * f i) = c * sumFinRat N f := by
  induction N with
  | zero => simp only [sumFinRat]; grind
  | succ k ih =>
    simp only [sumFinRat, ih]
    grind

theorem sumFinRat_mul_right (N : Nat) (c : Rat) (f : Fin N → Rat) :
    sumFinRat N (fun i => f i * c) = sumFinRat N f * c := by
  induction N with
  | zero => simp only [sumFinRat]; grind
  | succ k ih =>
    simp only [sumFinRat, ih]
    grind

theorem sumFinRat_const (N : Nat) (c : Rat) :
    sumFinRat N (fun _ => c) = (N : Rat) * c := by
  induction N with
  | zero => simp only [sumFinRat]; grind
  | succ k ih =>
    simp only [sumFinRat, ih]
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by exact_mod_cast rfl
    rw [hcast]
    grind

theorem sumFinRat_nonneg : ∀ {N : Nat} {f : Fin N → Rat}, (∀ i, 0 ≤ f i) → 0 ≤ sumFinRat N f
  | 0, _, _ => by simp only [sumFinRat]; grind
  | k + 1, f, h => by
    simp only [sumFinRat]
    have h1 := sumFinRat_nonneg (f := fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    grind

theorem sumFinRat_le : ∀ {N : Nat} {f g : Fin N → Rat}, (∀ i, f i ≤ g i) → sumFinRat N f ≤ sumFinRat N g
  | 0, _, _, _ => by simp only [sumFinRat]; grind
  | k + 1, f, g, h => by
    simp only [sumFinRat]
    have h1 := sumFinRat_le (f := fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (g := fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    grind

theorem sumFinRat_swap (M N : Nat) (f : Fin M → Fin N → Rat) :
    sumFinRat M (fun i => sumFinRat N (fun j => f i j)) =
    sumFinRat N (fun j => sumFinRat M (fun i => f i j)) := by
  induction M with
  | zero =>
    simp only [sumFinRat]
    symm
    rw [sumFinRat_const]
    grind
  | succ k ih =>
    simp only [sumFinRat]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFinRat_add]

theorem sumFinRat_single (N : Nat) (i0 : Fin N) (c : Rat) :
    sumFinRat N (fun i => if i = i0 then c else 0) = c := by
  induction N with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [sumFinRat]
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi0
      have hz : sumFinRat k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
        have hc0 : ∀ i : Fin k,
            (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
          intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          simp [hne]
        rw [sumFinRat_congr hc0, sumFinRat_const]; grind
      rw [hz]; simp only [↓reduceIte]; grind
    · have hlt : i0.val < k := by omega
      let i0' : Fin k := ⟨i0.val, hlt⟩
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i0 := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
      simp only [hne_last, ↓reduceIte]
      have hrew : sumFinRat k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = i0 then c else 0) =
          sumFinRat k (fun i : Fin k => if i = i0' then c else 0) := by
        apply sumFinRat_congr; intro i
        by_cases hi : i = i0'
        · subst hi
          have heq : (⟨i0'.val, Nat.lt_succ_of_lt i0'.isLt⟩ : Fin (k + 1)) = i0 := Fin.ext rfl
          simp [heq]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ i0 := by
            intro heq
            have hv : i.val = i0.val := congrArg Fin.val heq
            exact hi (Fin.ext hv)
          simp [hne, hi]
      rw [hrew, ih i0']; grind

theorem sumFinRat_exists_pos {N : Nat} {f : Fin N → Rat} (h : 0 < sumFinRat N f) :
    ∃ i : Fin N, 0 < f i := by
  exact Classical.byContradiction fun hnot => by
    have hle : sumFinRat N f ≤ sumFinRat N (fun _ => 0) := by
      apply sumFinRat_le; intro i
      exact Classical.byContradiction fun hi => hnot ⟨i, by grind⟩
    rw [sumFinRat_const] at hle
    grind

theorem sumFinRat_pigeonhole_ge {N : Nat} {c : Rat} {f : Fin N → Rat}
    (hN : 1 ≤ N) (hsum : (N : Rat) * c ≤ sumFinRat N f) :
    ∃ i : Fin N, c ≤ f i := by
  exact Classical.byContradiction fun hnot => by
    cases N with
    | zero => omega
    | succ k =>
      have hlt : ∀ i : Fin (k + 1), f i < c := fun i =>
        Classical.byContradiction fun hi => hnot ⟨i, by grind⟩
      have hstrict : ∀ m : Nat, ∀ g : Fin (m + 1) → Rat, (∀ j, g j < c) →
          sumFinRat (m + 1) g < ((m + 1 : Nat) : Rat) * c := by
        intro m
        induction m with
        | zero =>
          intro g hg
          simp only [sumFinRat]
          have h0 := hg ⟨0, by omega⟩
          have hc1 : ((1 : Nat) : Rat) = 1 := by exact_mod_cast rfl
          rw [hc1]; grind
        | succ m' ih =>
          intro g hg
          change sumFinRat (m' + 1) (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
            g ⟨m' + 1, Nat.lt_succ_self _⟩ < ((m' + 1 + 1 : Nat) : Rat) * c
          have h1 := ih (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun j => hg _)
          have h2 := hg ⟨m' + 1, Nat.lt_succ_self _⟩
          have hc1 : (((m' + 1 + 1 : Nat) : Rat)) * c = ((m' + 1 : Nat) : Rat) * c + c := by
            have hc0 : ((m' + 1 + 1 : Nat) : Rat) = ((m' + 1 : Nat) : Rat) + 1 := by exact_mod_cast rfl
            rw [hc0]; grind
          rw [hc1]; grind
      have hbad := hstrict k f hlt
      grind

theorem sumFinRat_split_pred (N : Nat) (P : Fin N → Bool) (f : Fin N → Rat) :
    sumFinRat N f =
      sumFinRat N (fun i => if P i then f i else 0) +
      sumFinRat N (fun i => if !P i then f i else 0) := by
  rw [← sumFinRat_add]
  apply sumFinRat_congr; intro i
  cases P i <;> simp <;> grind

theorem prodFinRat_const (N : Nat) (c : Rat) :
    prodFinRat N (fun _ => c) = c ^ N := by
  induction N with
  | zero => simp [prodFinRat, Rat.pow_zero]
  | succ k ih =>
    simp only [prodFinRat, ih, Rat.pow_succ]

theorem prodFinRat_nonneg : ∀ {N : Nat} {f : Fin N → Rat}, (∀ i, 0 ≤ f i) → 0 ≤ prodFinRat N f
  | 0, _, _ => by simp only [prodFinRat]; grind
  | k + 1, f, h => by
    simp only [prodFinRat]
    exact Rat.mul_nonneg
      (prodFinRat_nonneg (f := fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _))
      (h ⟨k, Nat.lt_succ_self k⟩)

theorem prodFinRat_split (a b : Nat) (f : Fin (a + b) → Rat) :
    prodFinRat (a + b) f =
      prodFinRat a (fun i => f ⟨i.val, by omega⟩) *
      prodFinRat b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, prodFinRat]
    have hrew : (fun i : Fin a => f ⟨i.val, i.isLt⟩) = f := by
      funext i; congr 1
    rw [hrew]; grind
  | succ k ih =>
    have hEq : a + (k + 1) = (a + k) + 1 := by omega
    -- unfold last factor cleanly
    calc prodFinRat (a + (k + 1)) f
        = prodFinRat (a + k) (fun i => f ⟨i.val, by omega⟩) * f ⟨a + k, by omega⟩ := rfl
      _ = (prodFinRat a (fun i => f ⟨i.val, by omega⟩) *
            prodFinRat k (fun j => f ⟨a + j.val, by omega⟩)) * f ⟨a + k, by omega⟩ := by
          rw [ih (fun i => f ⟨i.val, by omega⟩)]
      _ = prodFinRat a (fun i => f ⟨i.val, by omega⟩) *
            prodFinRat (k + 1) (fun j => f ⟨a + j.val, by omega⟩) := by
          simp only [prodFinRat]; grind

theorem sumFinRat_split (a b : Nat) (f : Fin (a + b) → Rat) :
    sumFinRat (a + b) f =
      sumFinRat a (fun i => f ⟨i.val, by omega⟩) +
      sumFinRat b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumFinRat]
    have hrew : (fun i : Fin a => f ⟨i.val, i.isLt⟩) = f := by
      funext i; congr 1
    rw [hrew]; grind
  | succ k ih =>
    calc sumFinRat (a + (k + 1)) f
        = sumFinRat (a + k) (fun i => f ⟨i.val, by omega⟩) + f ⟨a + k, by omega⟩ := rfl
      _ = (sumFinRat a (fun i => f ⟨i.val, by omega⟩) +
            sumFinRat k (fun j => f ⟨a + j.val, by omega⟩)) + f ⟨a + k, by omega⟩ := by
          rw [ih (fun i => f ⟨i.val, by omega⟩)]
      _ = sumFinRat a (fun i => f ⟨i.val, by omega⟩) +
            sumFinRat (k + 1) (fun j => f ⟨a + j.val, by omega⟩) := by
          simp only [sumFinRat]; grind

/-! ## Section 3: Bernoulli's Inequality, Quadratic Bernoulli & `n`-Variable AM-GM -/

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have h3 : 0 ≤ (-x) * (-x) := Rat.mul_nonneg h2 h2
    grind

/-- Classical Bernoulli inequality over `Rat`: for `1 + x ≥ 0`, `1 + n * x ≤ (1 + x)^n`. -/
theorem bernoulli_rat {x : Rat} (hx : 0 ≤ 1 + x) :
    ∀ n : Nat, 1 + (n : Rat) * x ≤ (1 + x) ^ n
  | 0 => by rw [Rat.pow_zero]; grind
  | n + 1 => by
    rw [Rat.pow_succ]
    have ih := bernoulli_rat hx n
    have hmul : (1 + (n : Rat) * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) :=
      rat_mul_le_mul_right ih hx
    have hsq : 0 ≤ (n : Rat) * (x * x) :=
      Rat.mul_nonneg (by exact_mod_cast Nat.zero_le n) (rat_sq_nonneg x)
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by exact_mod_cast rfl
    rw [hcast]
    grind

/-- Quadratic Bernoulli inequality for quantitative Sinkhorn ascent (`d ≥ 2`, `1 + x ≥ 0`):
    `1 + d * x + x^2 ≤ (1 + x)^d`. -/
theorem bernoulli_quad_rat {x : Rat} (hx : 0 ≤ 1 + x) :
    ∀ {d : Nat}, 2 ≤ d → 1 + (d : Rat) * x + x * x ≤ (1 + x) ^ d
  | 0, hd => by omega
  | 1, hd => by omega
  | 2, _ => by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]
    have hc2 : ((2 : Nat) : Rat) = 2 := by exact_mod_cast rfl
    rw [hc2]; grind
  | k + 3, _ => by
    have ih := bernoulli_quad_rat hx (d := k + 2) (by omega)
    rw [Rat.pow_succ (1 + x) (k + 2)]
    have hmul : (1 + ((k + 2 : Nat) : Rat) * x + x * x) * (1 + x) ≤
        (1 + x) ^ (k + 2) * (1 + x) :=
      rat_mul_le_mul_right ih hx
    have hk_ge : (2 : Rat) ≤ ((k + 2 : Nat) : Rat) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hdx_pos : 0 ≤ ((k + 2 : Nat) : Rat) + x := by grind
    have hextra : 0 ≤ (x * x) * (((k + 2 : Nat) : Rat) + x) :=
      Rat.mul_nonneg (rat_sq_nonneg x) hdx_pos
    have hcast : ((k + 3 : Nat) : Rat) = ((k + 2 : Nat) : Rat) + 1 := by exact_mod_cast rfl
    rw [hcast]
    grind

/-- Key Bernoulli step for inductive `n`-variable AM-GM:
    for `n ≥ 1` and `δ ≥ -1` with `1 - δ / n ≥ 0`, `(1 - δ / n)^n * (1 + δ) ≤ 1`. -/
theorem am_gm_step_rat {n : Nat} (hn : 1 ≤ n) {δ : Rat}
    (_h1 : 0 ≤ 1 + δ) (h2 : 0 ≤ 1 - δ / (n : Rat)) :
    (1 - δ / (n : Rat)) ^ n * (1 + δ) ≤ 1 := by
  have hn_pos : (0 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 0 < n)
  by_cases hz : 1 - δ / (n : Rat) = 0
  · rw [hz]
    cases n with
    | zero => omega
    | succ k =>
      rw [Rat.pow_succ]
      grind
  · have hpos : 0 < 1 - δ / (n : Rat) := by grind
    let a := 1 - δ / (n : Rat)
    let y := (δ / (n : Rat)) / a
    have hy1 : 1 + y = 1 / a := by
      have ha0 : a ≠ 0 := by grind
      grind
    have hy_pos : 0 < 1 + y := by
      rw [hy1]; exact rat_div_pos (by grind) hpos
    have hbern := bernoulli_rat (x := y) (by grind) n
    rw [hy1, rat_div_pow 1 a (by grind) n, rat_one_pow] at hbern
    have han_pos : 0 < a ^ n := rat_pow_pos hpos n
    -- Multiply `1 + n * y ≤ 1 / a^n` by `a^n > 0`:
    have hm1 : (1 + (n : Rat) * y) * a ^ n ≤ 1 := by
      exact (rat_le_div_iff han_pos).mp hbern
    -- Show `1 + δ ≤ 1 + n * y`:
    have hny : (n : Rat) * y = δ / a := by
      dsimp only [y]
      have hn0 : (n : Rat) ≠ 0 := by grind
      have ha0 : a ≠ 0 := by grind
      grind
    have hle_ny : 1 + δ ≤ 1 + (n : Rat) * y := by
      rw [hny]
      have hsq : 0 ≤ (δ * δ) / (n : Rat) := rat_div_nonneg (rat_sq_nonneg δ) hn_pos
      -- `(1 + δ) * a = 1 + δ - δ/n - δ^2/n ≤ 1 + δ - δ/n = a + δ`
      have hprod : (1 + δ) * a ≤ a + δ := by
        dsimp only [a]
        grind
      have hdiv : 1 + δ ≤ (a + δ) / a := (rat_le_div_iff hpos).mpr hprod
      have hsplit : (a + δ) / a = 1 + δ / a := by
        have ha0 : a ≠ 0 := by grind
        grind
      grind
    have hm2 : a ^ n * (1 + δ) ≤ a ^ n * (1 + (n : Rat) * y) :=
      rat_mul_le_mul_left hle_ny (by grind)
    dsimp only [a] at hm1 hm2
    grind

/-- **General `n`-Variable Rational AM-GM Inequality (`am_gm_rat`):**
    For all `n ≥ 1` and nonnegative `f : Fin n → Rat`,
    `prodFinRat n f ≤ (sumFinRat n f / n) ^ n`. -/
theorem am_gm_rat :
    ∀ {n : Nat}, 1 ≤ n → ∀ (f : Fin n → Rat), (∀ i, 0 ≤ f i) →
      prodFinRat n f ≤ (sumFinRat n f / (n : Rat)) ^ n
  | 0, hn, _, _ => by omega
  | 1, _, f, _ => by
    simp only [prodFinRat, sumFinRat, Rat.pow_succ, Rat.pow_zero]
    have hc1 : ((1 : Nat) : Rat) = 1 := by exact_mod_cast rfl
    rw [hc1]; grind
  | k + 2, _, f, hf => by
    let n := k + 1
    have hn : 1 ≤ n := by omega
    let f_init : Fin n → Rat := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let xn : Rat := f ⟨n, Nat.lt_succ_self n⟩
    have ih := am_gm_rat hn f_init (fun i => hf _)
    let Sn := sumFinRat n f_init
    let An := Sn / (n : Rat)
    let A := (Sn + xn) / ((n + 1 : Nat) : Rat)
    change prodFinRat n f_init * xn ≤ A ^ (n + 1)
    have hSn : 0 ≤ Sn := sumFinRat_nonneg (fun i => hf _)
    have hxn : 0 ≤ xn := hf _
    have hn_pos : (0 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < n + 1)
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by exact_mod_cast rfl
    by_cases hA0 : Sn + xn = 0
    · have hxn0 : xn = 0 := by grind
      have hA_zero : A = 0 := by dsimp only [A]; rw [hA0]; grind
      rw [hxn0, hA_zero, Rat.pow_succ]
      grind
    · have hA_pos : 0 < A := by
        dsimp only [A]
        exact rat_div_pos (by grind) hn1_pos
      let δ := (xn - A) / A
      have h1d : 1 + δ = xn / A := by
        have hA_ne : A ≠ 0 := by grind
        dsimp only [δ]; grind
      have h2d : 1 - δ / (n : Rat) = An / A := by
        have hA_ne : A ≠ 0 := by grind
        have hn_ne : (n : Rat) ≠ 0 := by grind
        have hrel : Sn + xn = ((n : Rat) + 1) * A := by
          dsimp only [A]; rw [hcast]
          have : ((n : Rat) + 1) ≠ 0 := by grind
          grind
        dsimp only [δ, An]
        grind
      have hAn_nonneg : 0 ≤ An := rat_div_nonneg hSn hn_pos
      have hstep := am_gm_step_rat hn
        (δ := δ)
        (by rw [h1d]; exact rat_div_nonneg hxn hA_pos)
        (by rw [h2d]; exact rat_div_nonneg hAn_nonneg hA_pos)
      rw [h1d, h2d, rat_div_pow An A (by grind) n] at hstep
      -- `(An^n / A^n) * (xn / A) ≤ 1  =>  An^n * xn ≤ A^(n+1)`
      have hApow_pos : 0 < A ^ (n + 1) := rat_pow_pos hA_pos (n + 1)
      have hmulA : ((An ^ n / A ^ n) * (xn / A)) * A ^ (n + 1) ≤ 1 * A ^ (n + 1) :=
        rat_mul_le_mul_right hstep (by grind)
      have hlhs_eq : ((An ^ n / A ^ n) * (xn / A)) * A ^ (n + 1) = An ^ n * xn := by
        rw [Rat.pow_succ A n]
        have hA_ne : A ≠ 0 := by grind
        have hAn_ne : A ^ n ≠ 0 := by have := rat_pow_pos hA_pos n; grind
        grind
      rw [hlhs_eq] at hmulA
      have hprod_le : prodFinRat n f_init * xn ≤ An ^ n * xn :=
        rat_mul_le_mul_right ih hxn
      grind

/-- Two-group weighted integer AM-GM (`a` copies of `x ≥ 0` and `b` copies of `y ≥ 0`, `a + b ≥ 1`):
    `x ^ a * y ^ b ≤ ((a * x + b * y) / (a + b)) ^ (a + b)`. -/
theorem am_gm_two_blocks {a b : Nat} (hab : 1 ≤ a + b) {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ a * y ^ b ≤ (((a : Rat) * x + (b : Rat) * y) / ((a + b : Nat) : Rat)) ^ (a + b) := by
  let vec : Fin (a + b) → Rat := fun i => if i.val < a then x else y
  have hvec : ∀ i, 0 ≤ vec i := fun i => by dsimp only [vec]; split <;> assumption
  have ham := am_gm_rat hab vec hvec
  have hprod : prodFinRat (a + b) vec = x ^ a * y ^ b := by
    rw [prodFinRat_split a b vec]
    have hp1 : prodFinRat a (fun i : Fin a => vec ⟨i.val, by omega⟩) = x ^ a := by
      have hc : (fun i : Fin a => vec ⟨i.val, by omega⟩) = fun _ => x := by
        funext i; dsimp only [vec]; simp [i.isLt]
      rw [hc, prodFinRat_const]
    have hp2 : prodFinRat b (fun j : Fin b => vec ⟨a + j.val, by omega⟩) = y ^ b := by
      have hc : (fun j : Fin b => vec ⟨a + j.val, by omega⟩) = fun _ => y := by
        funext j; dsimp only [vec]
        have hnot : ¬ (a + j.val < a) := by omega
        simp [hnot]
      rw [hc, prodFinRat_const]
    rw [hp1, hp2]
  have hsum : sumFinRat (a + b) vec = (a : Rat) * x + (b : Rat) * y := by
    rw [sumFinRat_split a b vec]
    have hs1 : sumFinRat a (fun i : Fin a => vec ⟨i.val, by omega⟩) = (a : Rat) * x := by
      have hc : (fun i : Fin a => vec ⟨i.val, by omega⟩) = fun _ => x := by
        funext i; dsimp only [vec]; simp [i.isLt]
      rw [hc, sumFinRat_const]
    have hs2 : sumFinRat b (fun j : Fin b => vec ⟨a + j.val, by omega⟩) = (b : Rat) * y := by
      have hc : (fun j : Fin b => vec ⟨a + j.val, by omega⟩) = fun _ => y := by
        funext j; dsimp only [vec]
        have hnot : ¬ (a + j.val < a) := by omega
        simp [hnot]
      rw [hc, sumFinRat_const]
    rw [hs1, hs2]
  rw [hprod, hsum] at ham
  exact ham

/-! ## Section 4: `f_m(u)` Monotonicity, Young/Hölder, Power Tangents, & Chord Convexity -/

/-- Kim–Liu finite-`m` exponential approximation `f_m(u) = (1 + u / m)_+^m`. -/
def fApprox (m : Nat) (u : Rat) : Rat :=
  posPart (1 + u / (m : Rat)) ^ m

theorem fApprox_nonneg (m : Nat) (u : Rat) : 0 ≤ fApprox m u :=
  rat_pow_nonneg (posPart_nonneg _) m

theorem fApprox_ge_one_add {m : Nat} (hm : 1 ≤ m) (u : Rat) :
    1 + u ≤ fApprox m u := by
  unfold fApprox
  by_cases h : 0 ≤ 1 + u / (m : Rat)
  · rw [posPart_of_nonneg h]
    have hb := bernoulli_rat h m
    have hm_ne : (m : Rat) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hmu : (m : Rat) * (u / (m : Rat)) = u := by grind
    grind
  · have hlt : 1 + u / (m : Rat) < 0 := by grind
    have hm_ge1 : (1 : Rat) ≤ (m : Rat) := by exact_mod_cast hm
    have hu_neg : u < -(m : Rat) := by
      have hm_pos : (0 : Rat) < (m : Rat) := by grind
      have : u / (m : Rat) < -1 := by grind
      have := (rat_div_lt_iff hm_pos).mp this
      grind
    have h1u : 1 + u ≤ 0 := by grind
    have h0 : 0 ≤ posPart (1 + u / (m : Rat)) ^ m := rat_pow_nonneg (posPart_nonneg _) m
    grind

/-- Monotonicity of `fApprox m u` in `m ≥ 1`:
    `(1 + u / m)_+^m ≤ (1 + u / (m + 1))_+^(m + 1)`. -/
theorem fApprox_succ_le {m : Nat} (hm : 1 ≤ m) (u : Rat) :
    fApprox m u ≤ fApprox (m + 1) u := by
  unfold fApprox
  by_cases h : 0 ≤ 1 + u / (m : Rat)
  · rw [posPart_of_nonneg h]
    have ham := am_gm_two_blocks (a := m) (b := 1) (by omega) h (y := 1) (by grind)
    rw [Rat.pow_succ 1 0, Rat.pow_zero] at ham
    have hm_ne : (m : Rat) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hc1 : ((1 : Nat) : Rat) = 1 := by exact_mod_cast rfl
    have hcm1 : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by exact_mod_cast rfl
    have hmean : ((m : Rat) * (1 + u / (m : Rat)) + (1 : Rat) * 1) / ((m + 1 : Nat) : Rat) =
        1 + u / ((m + 1 : Nat) : Rat) := by
      rw [hcm1]
      have hm1_ne : (m : Rat) + 1 ≠ 0 := by grind
      grind
    rw [hc1, hmean] at ham
    have hpos_m1 : 0 ≤ 1 + u / ((m + 1 : Nat) : Rat) := by
      rw [← hmean]
      have hm_nn : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
      have hprod_nn : 0 ≤ (m : Rat) * (1 + u / (m : Rat)) := Rat.mul_nonneg hm_nn h
      exact rat_div_nonneg (by grind) (by exact_mod_cast (by omega : 0 < m + 1))
    rw [posPart_of_nonneg hpos_m1]
    grind
  · have hle : 1 + u / (m : Rat) ≤ 0 := by grind
    rw [posPart_of_le_zero hle]
    cases m with
    | zero => omega
    | succ k =>
      rw [Rat.pow_succ 0 k]
      have h0 : (0 : Rat) ^ k * 0 = 0 := by grind
      rw [h0]
      exact rat_pow_nonneg (posPart_nonneg _) (k + 2)

theorem fApprox_mono {m M : Nat} (hm : 1 ≤ m) (hM : m ≤ M) (u : Rat) :
    fApprox m u ≤ fApprox M u := by
  have hdiff : ∀ d : Nat, fApprox m u ≤ fApprox (m + d) u := by
    intro d
    induction d with
    | zero => simp
    | succ d' ih =>
      have hstep := fApprox_succ_le (m := m + d') (by omega) u
      grind
  have hEq : M = m + (M - m) := by omega
  rw [hEq]
  exact hdiff (M - m)

/-- Young's inequality for integer exponent `d ≥ 2` (`u, v ≥ 0`):
    `d * (u ^ (d - 1) * v) ≤ (d - 1) * u ^ d + v ^ d`. -/
theorem young_int_rat {d : Nat} (hd : 2 ≤ d) {u v : Rat} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (d : Rat) * (u ^ (d - 1) * v) ≤ ((d - 1 : Nat) : Rat) * u ^ d + v ^ d := by
  have hab : (d - 1) + 1 = d := by omega
  have ham := am_gm_two_blocks (a := d - 1) (b := 1) (by omega)
    (rat_pow_nonneg hu d) (rat_pow_nonneg hv d)
  rw [hab] at ham
  have hlhs : (u ^ d) ^ (d - 1) * (v ^ d) ^ 1 = (u ^ (d - 1) * v) ^ d := by
    have hv1 : (v ^ d) ^ 1 = v ^ d := by rw [Rat.pow_succ, Rat.pow_zero]; grind
    have hu1 : (u ^ d) ^ (d - 1) = (u ^ (d - 1)) ^ d := by
      rw [← rat_pow_mul u d (d - 1), Nat.mul_comm d (d - 1), rat_pow_mul u (d - 1) d]
    rw [hv1, hu1, ← rat_mul_pow]
  rw [hlhs] at ham
  have hc1 : ((1 : Nat) : Rat) = 1 := by exact_mod_cast rfl
  rw [hc1] at ham
  have hprod_nonneg : 0 ≤ u ^ (d - 1) * v := Rat.mul_nonneg (rat_pow_nonneg hu _) hv
  have hrhs_nonneg : 0 ≤ (((d - 1 : Nat) : Rat) * u ^ d + 1 * v ^ d) / (d : Rat) :=
    rat_div_nonneg
      (by have := rat_pow_nonneg hu d; have := rat_pow_nonneg hv d
          have : (0 : Rat) ≤ ((d - 1 : Nat) : Rat) := by exact_mod_cast Nat.zero_le _
          have := Rat.mul_nonneg this (rat_pow_nonneg hu d); grind)
      (by exact_mod_cast (by omega : 0 < d))
  have hle := rat_le_of_pow_le_pow hprod_nonneg hrhs_nonneg (by omega) ham
  have hd_pos : (0 : Rat) < (d : Rat) := by exact_mod_cast (by omega : 0 < d)
  have hm := (rat_le_div_iff hd_pos).mp hle
  grind

/-- **General `N`-Point Root-Free Integer-Exponent Hölder Inequality (`holder_fin_rat`):**
    For `d ≥ 2`, nonnegative `u, w : Fin N → Rat`,
    `(∑_i u_i^(d-1) * w_i)^d ≤ (∑_i u_i^d)^(d - 1) * (∑_i w_i^d)`. -/
theorem holder_fin_rat {N d : Nat} (hd : 2 ≤ d) (u w : Fin N → Rat)
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) :
    (sumFinRat N (fun i => u i ^ (d - 1) * w i)) ^ d ≤
      (sumFinRat N (fun i => u i ^ d)) ^ (d - 1) * sumFinRat N (fun i => w i ^ d) := by
  let U := sumFinRat N (fun i => u i ^ d)
  let W := sumFinRat N (fun i => w i ^ d)
  have hU : 0 ≤ U := sumFinRat_nonneg (fun i => rat_pow_nonneg (hu i) d)
  have hW : 0 ≤ W := sumFinRat_nonneg (fun i => rat_pow_nonneg (hw i) d)
  by_cases hU0 : U = 0
  · -- If `∑ u_i^d = 0`, every `u_i^(d-1) * w_i = 0`!
    have hall0 : ∀ i : Fin N, u i ^ (d - 1) * w i = 0 := by
      intro i
      have hui_le : u i ^ d ≤ U := by
        have hsingle : sumFinRat N (fun j => if j = i then u j ^ d else 0) ≤ U := by
          apply sumFinRat_le; intro j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]; exact rat_pow_nonneg (hu j) d
        have hval : sumFinRat N (fun j => if j = i then u i ^ d else 0) = u i ^ d :=
          sumFinRat_single N i (u i ^ d)
        have hrew : (fun j : Fin N => if j = i then u j ^ d else 0) =
            (fun j : Fin N => if j = i then u i ^ d else 0) := by
          funext j; by_cases hj : j = i <;> simp [hj]
        rw [hrew] at hsingle
        grind
      have hui0 : u i ^ d = 0 := by have := rat_pow_nonneg (hu i) d; grind
      have hu0 : u i = 0 := by
        exact Classical.byContradiction fun hne => by
          have hpos : 0 < u i := by have := hu i; grind
          have := rat_pow_pos hpos d
          grind
      have hd1 : 1 ≤ d - 1 := by omega
      cases hdm : d - 1 with
      | zero => omega
      | succ k => rw [hu0, Rat.pow_succ]; grind
    rw [sumFinRat_congr hall0, sumFinRat_const]
    have hz : ((N : Rat) * 0) ^ d = 0 := by
      cases d with
      | zero => omega
      | succ k => rw [Rat.pow_succ]; grind
    rw [hz]
    exact Rat.mul_nonneg (rat_pow_nonneg hU _) hW
  · by_cases hW0 : W = 0
    · have hall0 : ∀ i : Fin N, u i ^ (d - 1) * w i = 0 := by
        intro i
        have hwi_le : w i ^ d ≤ W := by
          have hsingle : sumFinRat N (fun j => if j = i then w i ^ d else 0) ≤ W := by
            apply sumFinRat_le; intro j
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]; exact rat_pow_nonneg (hw j) d
          rw [sumFinRat_single] at hsingle; exact hsingle
        have hwi0 : w i ^ d = 0 := by have := rat_pow_nonneg (hw i) d; grind
        have hw0 : w i = 0 := by
          exact Classical.byContradiction fun hne => by
            have hpos : 0 < w i := by have := hw i; grind
            have := rat_pow_pos hpos d; grind
        rw [hw0]; grind
      rw [sumFinRat_congr hall0, sumFinRat_const]
      have hz : ((N : Rat) * 0) ^ d = 0 := by
        cases d with
        | zero => omega
        | succ k => rw [Rat.pow_succ]; grind
      rw [hz]; exact Rat.mul_nonneg (rat_pow_nonneg hU _) hW
    · -- Both `U > 0` and `W > 0`: normalize in Young's inequality without roots!
      -- Wait: apply Young to `u'_i = u_i * S` and `w'_i = w_i * U` where `S = ∑ u_j^(d-1) w_j`!
      -- CHECK THAT ROOT-FREE NORMALIZATION TRICK!!
      -- If `u'_i = u_i * S` and `w'_i = w_i * U` (`S ≥ 0`):
      -- `u'_i^(d-1) * w'_i = S^(d-1) * U * (u_i^(d-1) w_i)` -> sum over `i` is `S^d * U`!
      -- `∑ u'_i^d = S^d * U`, and `∑ w'_i^d = U^d * W`!
      -- Young gives: `d * (S^d * U) ≤ (d - 1) * (S^d * U) + U^d * W  =>  S^d * U ≤ U^d * W`
      -- Divide by `U > 0` => `S^d ≤ U^(d - 1) * W`!! ZERO ROOTS!!
      let S := sumFinRat N (fun i => u i ^ (d - 1) * w i)
      have hS : 0 ≤ S := sumFinRat_nonneg (fun i =>
        Rat.mul_nonneg (rat_pow_nonneg (hu i) _) (hw i))
      have hU_pos : 0 < U := by grind
      have hyoung_sum :
          (d : Rat) * sumFinRat N (fun i => (u i * S) ^ (d - 1) * (w i * U)) ≤
            ((d - 1 : Nat) : Rat) * sumFinRat N (fun i => (u i * S) ^ d) +
            sumFinRat N (fun i => (w i * U) ^ d) := by
        rw [← sumFinRat_mul_left, ← sumFinRat_mul_left, ← sumFinRat_add]
        apply sumFinRat_le; intro i
        exact young_int_rat hd (Rat.mul_nonneg (hu i) hS) (Rat.mul_nonneg (hw i) hU)
      have hlhs : sumFinRat N (fun i => (u i * S) ^ (d - 1) * (w i * U)) = S ^ d * U := by
        have hrew : (fun i : Fin N => (u i * S) ^ (d - 1) * (w i * U)) =
            (fun i : Fin N => (S ^ (d - 1) * U) * (u i ^ (d - 1) * w i)) := by
          funext i; rw [rat_mul_pow]; grind
        rw [hrew, sumFinRat_mul_left]
        change (S ^ (d - 1) * U) * S = S ^ d * U
        have hd1 : (d - 1) + 1 = d := by omega
        have hsp : S ^ d = S ^ (d - 1) * S := by
          conv => lhs; rw [← hd1]
          rw [Rat.pow_succ]
        rw [hsp]; grind
      have hr1 : sumFinRat N (fun i => (u i * S) ^ d) = S ^ d * U := by
        have hrew : (fun i : Fin N => (u i * S) ^ d) = (fun i : Fin N => S ^ d * u i ^ d) := by
          funext i; rw [rat_mul_pow]; grind
        rw [hrew, sumFinRat_mul_left]
      have hr2 : sumFinRat N (fun i => (w i * U) ^ d) = U ^ d * W := by
        have hrew : (fun i : Fin N => (w i * U) ^ d) = (fun i : Fin N => U ^ d * w i ^ d) := by
          funext i; rw [rat_mul_pow]; grind
        rw [hrew, sumFinRat_mul_left]
      rw [hlhs, hr1, hr2] at hyoung_sum
      have hcast : (d : Rat) * (S ^ d * U) = ((d - 1 : Nat) : Rat) * (S ^ d * U) + S ^ d * U := by
        have hc0 : (d : Rat) = ((d - 1 : Nat) : Rat) + 1 := by
          have hd1 : d = (d - 1) + 1 := by omega
          conv => lhs; rw [hd1]
          exact_mod_cast rfl
        rw [hc0]; grind
      rw [hcast] at hyoung_sum
      have hSU : U * S ^ d ≤ U * (U ^ (d - 1) * W) := by
        have hUpow : U ^ d = U * U ^ (d - 1) := by
          have hd1 : d = (d - 1) + 1 := by omega
          conv => lhs; rw [hd1]
          rw [Rat.pow_succ]; grind
        have h1 : S ^ d * U ≤ U ^ d * W := by grind
        have h2 : U * S ^ d = S ^ d * U := by grind
        have h3 : U ^ d * W = U * (U ^ (d - 1) * W) := by rw [hUpow]; grind
        grind
      exact rat_le_of_mul_le_mul_left hU_pos hSU

/-- Two-term weighted integer-exponent Hölder inequality (`p1, p2 ≥ 0`, `m ≥ 2`, `s1, s2, A, B ≥ 0`):
    `(p1 * s1^(m - 1) * A + p2 * s2^(m - 1) * B)^m ≤ (p1 * s1^m + p2 * s2^m)^(m - 1) * (p1 * A^m + p2 * B^m)`. -/
theorem holder_two_weighted_rat {m : Nat} (hm : 2 ≤ m)
    {p1 p2 s1 s2 A B : Rat}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (p1 * s1 ^ (m - 1) * A + p2 * s2 ^ (m - 1) * B) ^ m ≤
      (p1 * s1 ^ m + p2 * s2 ^ m) ^ (m - 1) * (p1 * A ^ m + p2 * B ^ m) := by
  -- Use exact same root-free Young normalization `u' = s * S, w' = A * U` with weights `p1, p2`!
  let S := p1 * s1 ^ (m - 1) * A + p2 * s2 ^ (m - 1) * B
  let U := p1 * s1 ^ m + p2 * s2 ^ m
  let W := p1 * A ^ m + p2 * B ^ m
  have hS : 0 ≤ S := by
    have t1 := Rat.mul_nonneg (Rat.mul_nonneg hp1 (rat_pow_nonneg hs1 (m - 1))) hA
    have t2 := Rat.mul_nonneg (Rat.mul_nonneg hp2 (rat_pow_nonneg hs2 (m - 1))) hB
    grind
  have hU : 0 ≤ U := by
    have t1 := Rat.mul_nonneg hp1 (rat_pow_nonneg hs1 m)
    have t2 := Rat.mul_nonneg hp2 (rat_pow_nonneg hs2 m)
    grind
  have hW : 0 ≤ W := by
    have t1 := Rat.mul_nonneg hp1 (rat_pow_nonneg hA m)
    have t2 := Rat.mul_nonneg hp2 (rat_pow_nonneg hB m)
    grind
  by_cases hU0 : U = 0
  · have ht1 : p1 * s1 ^ m = 0 := by
      have := Rat.mul_nonneg hp1 (rat_pow_nonneg hs1 m)
      have := Rat.mul_nonneg hp2 (rat_pow_nonneg hs2 m)
      grind
    have ht2 : p2 * s2 ^ m = 0 := by
      have := Rat.mul_nonneg hp1 (rat_pow_nonneg hs1 m)
      have := Rat.mul_nonneg hp2 (rat_pow_nonneg hs2 m)
      grind
    have hs1_0 : p1 * s1 ^ (m - 1) = 0 := by
      by_cases hp10 : p1 = 0
      · rw [hp10]; grind
      · have hs1m : s1 ^ m = 0 := by grind
        have hs1z : s1 = 0 := Classical.byContradiction fun hne => by
          have := rat_pow_pos (by grind : 0 < s1) m; grind
        cases hmm : m - 1 with
        | zero => omega
        | succ k => rw [hs1z, Rat.pow_succ]; grind
    have hs2_0 : p2 * s2 ^ (m - 1) = 0 := by
      by_cases hp20 : p2 = 0
      · rw [hp20]; grind
      · have hs2m : s2 ^ m = 0 := by grind
        have hs2z : s2 = 0 := Classical.byContradiction fun hne => by
          have := rat_pow_pos (by grind : 0 < s2) m; grind
        cases hmm : m - 1 with
        | zero => omega
        | succ k => rw [hs2z, Rat.pow_succ]; grind
    have hSz : S = 0 := by dsimp only [S]; rw [hs1_0, hs2_0]; grind
    change S ^ m ≤ U ^ (m - 1) * W
    rw [hSz]
    cases m with
    | zero => omega
    | succ k =>
      rw [Rat.pow_succ 0 k]
      have : (0 : Rat) ^ k * 0 = 0 := by grind
      rw [this]
      exact Rat.mul_nonneg (rat_pow_nonneg hU _) hW
  · have hU_pos : 0 < U := by grind
    have hy1 := young_int_rat hm (Rat.mul_nonneg hs1 hS) (Rat.mul_nonneg hA hU)
    have hy2 := young_int_rat hm (Rat.mul_nonneg hs2 hS) (Rat.mul_nonneg hB hU)
    have h1 := rat_mul_le_mul_left hy1 hp1
    have h2 := rat_mul_le_mul_left hy2 hp2
    rw [rat_mul_pow, rat_mul_pow, rat_mul_pow] at h1
    rw [rat_mul_pow, rat_mul_pow, rat_mul_pow] at h2
    have hsp : S ^ m = S ^ (m - 1) * S := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv => lhs; rw [hm1]
      rw [Rat.pow_succ]
    have hup : U ^ m = U * U ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv => lhs; rw [hm1]
      rw [Rat.pow_succ]; grind
    have hcast : (m : Rat) * (S ^ m * U) = ((m - 1 : Nat) : Rat) * (S ^ m * U) + S ^ m * U := by
      have hc0 : (m : Rat) = ((m - 1 : Nat) : Rat) + 1 := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv => lhs; rw [hm1]
        exact_mod_cast rfl
      rw [hc0]; grind
    have hlhs_sum : p1 * ((m : Rat) * (s1 ^ (m - 1) * S ^ (m - 1) * (A * U))) +
        p2 * ((m : Rat) * (s2 ^ (m - 1) * S ^ (m - 1) * (B * U))) = (m : Rat) * (S ^ m * U) := by
      rw [hsp]; dsimp only [S]; grind
    have hrhs_sum : p1 * (((m - 1 : Nat) : Rat) * (s1 ^ m * S ^ m) + A ^ m * U ^ m) +
        p2 * (((m - 1 : Nat) : Rat) * (s2 ^ m * S ^ m) + B ^ m * U ^ m) =
        ((m - 1 : Nat) : Rat) * (S ^ m * U) + U ^ m * W := by
      dsimp only [U, W]; grind
    have hcomb : (m : Rat) * (S ^ m * U) ≤ ((m - 1 : Nat) : Rat) * (S ^ m * U) + U ^ m * W := by
      rw [← hlhs_sum, ← hrhs_sum]; grind
    rw [hcast] at hcomb
    have hSU : U * S ^ m ≤ U * (U ^ (m - 1) * W) := by
      have h0 : S ^ m * U ≤ U ^ m * W := by grind
      have hA1 : U * S ^ m = S ^ m * U := by grind
      have hA2 : U ^ m * W = U * (U ^ (m - 1) * W) := by rw [hup]; grind
      grind
    exact rat_le_of_mul_le_mul_left hU_pos hSU

/-- **Root-Free Rational Power Tangent #1 (`1 ≤ q ≤ p`, `1 + s ≥ 0`):**
    `posPart (1 + (p / q) * s) ^ q ≤ (1 + s) ^ p`. -/
theorem power_tangent_convex {p q : Nat} (hq : 1 ≤ q) (hpq : q ≤ p) {s : Rat} (hs : 0 ≤ 1 + s) :
    posPart (1 + ((p : Rat) / (q : Rat)) * s) ^ q ≤ (1 + s) ^ p := by
  let X := 1 + ((p : Rat) / (q : Rat)) * s
  by_cases hX : 0 ≤ X
  · rw [posPart_of_nonneg hX]
    have hab : (p - q) + q = p := by omega
    have ham := am_gm_two_blocks (a := p - q) (b := q) (by omega) (x := 1) (y := X) (by grind) hX
    rw [hab, rat_one_pow] at ham
    have hq_ne : (q : Rat) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hp_ne : (p : Rat) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hsub_cast : ((p - q : Nat) : Rat) = (p : Rat) - (q : Rat) := by
      have h1 : ((p - q + q : Nat) : Rat) = ((p - q : Nat) : Rat) + (q : Rat) := by exact_mod_cast rfl
      rw [hab] at h1; grind
    have hmean : (((p - q : Nat) : Rat) * 1 + (q : Rat) * X) / (p : Rat) = 1 + s := by
      rw [hsub_cast]; dsimp only [X]; grind
    rw [hmean] at ham
    grind
  · have hle : X ≤ 0 := by grind
    rw [posPart_of_le_zero hle]
    cases q with
    | zero => omega
    | succ k =>
      rw [Rat.pow_succ 0 k]
      have : (0 : Rat) ^ k * 0 = 0 := by grind
      rw [this]
      exact rat_pow_nonneg hs p

/-- **Root-Free Rational Power Tangent #2 (`1 ≤ q ≤ p`, `1 + τ ≥ 0`):**
    `(1 + τ) ^ q ≤ (1 + (q / p) * τ) ^ p`.
    Used directly at the stationary point `u_*` of the Red potential `(a + γ u)^m0 / (1 + u)^w`. -/
theorem power_tangent_concave {p q : Nat} (hq : 1 ≤ q) (hpq : q ≤ p) {τ : Rat} (hτ : 0 ≤ 1 + τ) :
    (1 + τ) ^ q ≤ (1 + ((q : Rat) / (p : Rat)) * τ) ^ p := by
  have hab : (p - q) + q = p := by omega
  have ham := am_gm_two_blocks (a := p - q) (b := q) (by omega) (x := 1) (y := 1 + τ) (by grind) hτ
  rw [hab, rat_one_pow] at ham
  have hp_ne : (p : Rat) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hsub_cast : ((p - q : Nat) : Rat) = (p : Rat) - (q : Rat) := by
    have h1 : ((p - q + q : Nat) : Rat) = ((p - q : Nat) : Rat) + (q : Rat) := by exact_mod_cast rfl
    rw [hab] at h1; grind
  have hmean : (((p - q : Nat) : Rat) * 1 + (q : Rat) * (1 + τ)) / (p : Rat) =
      1 + ((q : Rat) / (p : Rat)) * τ := by
    rw [hsub_cast]; grind
  rw [hmean] at ham
  grind

/-- **Root-Free Minkowski Partition Convexity (`pow_add_bound_of_pow_le`):**
    For any `d ≥ 1`, `A1, A2, Z ≥ 0`, and `r1, r2 > 0`,
    `(A1 ^ d ≤ r1 ^ d * Z ∧ A2 ^ d ≤ r2 ^ d * Z) → (A1 + A2) ^ d ≤ (r1 + r2) ^ d * Z`. -/
theorem pow_add_bound_of_pow_le {d : Nat} (hd : 1 ≤ d)
    {A1 A2 r1 r2 Z : Rat}
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1 : A1 ^ d ≤ r1 ^ d * Z) (h2 : A2 ^ d ≤ r2 ^ d * Z) :
    (A1 + A2) ^ d ≤ (r1 + r2) ^ d * Z := by
  cases d with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp only [Rat.pow_succ, Rat.pow_zero] at h1 h2 ⊢
      grind
    | succ m =>
      -- `d = m + 2 ≥ 2`: apply `holder_two_weighted_rat` with `p1 = p2 = 1`, `s_i = r_i`,
      -- `X_i = A_i / r_i`!
      let d' := m + 2
      have hd2 : 2 ≤ d' := by omega
      have hr1_ne : r1 ≠ 0 := by grind
      have hr2_ne : r2 ≠ 0 := by grind
      let X1 := A1 / r1
      let X2 := A2 / r2
      have hX1 : 0 ≤ X1 := rat_div_nonneg hA1 hr1
      have hX2 : 0 ≤ X2 := rat_div_nonneg hA2 hr2
      have hh := holder_two_weighted_rat hd2
        (p1 := r1) (p2 := r2) (s1 := 1) (s2 := 1) (A := X1) (B := X2)
        (by grind) (by grind) (by grind) (by grind) hX1 hX2
      rw [rat_one_pow (d' - 1), rat_one_pow d'] at hh
      have hlhs : r1 * 1 * X1 + r2 * 1 * X2 = A1 + A2 := by dsimp only [X1, X2]; grind
      have hrhs1 : r1 * 1 + r2 * 1 = r1 + r2 := by grind
      have hrhs2 : r1 * X1 ^ d' + r2 * X2 ^ d' ≤ (r1 + r2) * Z := by
        have hx1p : r1 * X1 ^ d' ≤ r1 * Z := by
          rw [rat_div_pow A1 r1 hr1_ne d']
          have hr1d_pos : 0 < r1 ^ d' := rat_pow_pos hr1 d'
          have hdiv : A1 ^ d' / r1 ^ d' ≤ Z := (rat_div_le_iff hr1d_pos).mpr (by grind)
          have hm := rat_mul_le_mul_left hdiv (by grind : 0 ≤ r1)
          exact hm
        have hx2p : r2 * X2 ^ d' ≤ r2 * Z := by
          rw [rat_div_pow A2 r2 hr2_ne d']
          have hr2d_pos : 0 < r2 ^ d' := rat_pow_pos hr2 d'
          have hdiv : A2 ^ d' / r2 ^ d' ≤ Z := (rat_div_le_iff hr2d_pos).mpr (by grind)
          exact rat_mul_le_mul_left hdiv (by grind : 0 ≤ r2)
        grind
      rw [hlhs, hrhs1] at hh
      have hrr_nonneg : 0 ≤ (r1 + r2) ^ (d' - 1) := rat_pow_nonneg (by grind) _
      have hm := rat_mul_le_mul_left hrhs2 hrr_nonneg
      have hpow_rr : (r1 + r2) ^ (d' - 1) * (r1 + r2) = (r1 + r2) ^ d' := by
        have hd1 : d' = (d' - 1) + 1 := by omega
        conv => rhs; rw [hd1]
        rw [Rat.pow_succ]
      have hm2 : (r1 + r2) ^ (d' - 1) * ((r1 + r2) * Z) = (r1 + r2) ^ d' * Z := by
        rw [← hpow_rr]; grind
      rw [hm2] at hm
      exact Rat.le_trans hh hm

/-- **Root-Free Multicolor Partition Selection (`multicolor_partition_pigeonhole`):**
    If `A : Fin m → Rat` (`A_i ≥ 0`), `h : Fin m → Rat` (`h_i > 0`), `μ > 0` with `∑_i h_i ≤ μ`,
    and `(∑_i A_i)^d ≥ μ^d * Z` (`Z ≥ 0`, `d ≥ 1`), then SOME `i : Fin m` satisfies
    `A_i ^ d ≥ h_i ^ d * Z` (Kim–Liu Eq. (5) / line 836). -/
theorem multicolor_partition_pigeonhole {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {A h : Fin m → Rat} {μ Z : Rat}
    (hA : ∀ i, 0 ≤ A i) (hh : ∀ i, 0 < h i) (hμ : 0 < μ) (_hZ : 0 ≤ Z)
    (hsum_h : sumFinRat m h ≤ μ)
    (htot : μ ^ d * Z ≤ (sumFinRat m A) ^ d) :
    ∃ i : Fin m, h i ^ d * Z ≤ A i ^ d := by
  exact Classical.byContradiction fun hnot => by
    -- If every `A_i ^ d < h_i ^ d * Z`, first note `Z > 0` and `∑ A_i > 0`!
    have hlt : ∀ i : Fin m, A i ^ d < h i ^ d * Z := fun i =>
      Classical.byContradiction fun hi => hnot ⟨i, by grind⟩
    have h0_idx : Fin m := ⟨0, by omega⟩
    have hZ_pos : 0 < Z := by
      have h0 := hlt h0_idx
      have hA0_pow : 0 ≤ A h0_idx ^ d := rat_pow_nonneg (hA h0_idx) d
      have hh0_pow : 0 < h h0_idx ^ d := rat_pow_pos (hh h0_idx) d
      exact Classical.byContradiction fun hz => by
        have hle0 : Z ≤ 0 := by grind
        have : h h0_idx ^ d * Z ≤ 0 := rat_mul_nonpos_of_nonneg_of_nonpos (by grind) hle0
        grind
    have hsumA_pos : 0 < sumFinRat m A := by
      have hμZ_pos : 0 < μ ^ d * Z := Rat.mul_pos (rat_pow_pos hμ d) hZ_pos
      have hpow_pos : 0 < (sumFinRat m A) ^ d := by grind
      have hsumA_nn : 0 ≤ sumFinRat m A := sumFinRat_nonneg hA
      exact Classical.byContradiction fun hz => by
        have : sumFinRat m A = 0 := by grind
        rw [this] at hpow_pos
        cases d with
        | zero => omega
        | succ k => rw [Rat.pow_succ] at hpow_pos; grind
    -- For each `i`, `(A_i * μ)^d = A_i^d * μ^d < h_i^d * (μ^d * Z) ≤ h_i^d * (∑ A)^d = (h_i * ∑ A)^d`!
    have hlin_lt : ∀ i : Fin m, A i * μ < h i * sumFinRat m A := by
      intro i
      apply rat_lt_of_pow_lt_pow
        (Rat.mul_nonneg (hA i) (by grind))
        (Rat.mul_nonneg (by grind) (by grind)) (n := d)
      rw [rat_mul_pow, rat_mul_pow]
      have h1 : A i ^ d * μ ^ d < (h i ^ d * Z) * μ ^ d :=
        rat_mul_lt_mul_right (hlt i) (rat_pow_pos hμ d)
      have h2 : h i ^ d * (μ ^ d * Z) ≤ h i ^ d * (sumFinRat m A) ^ d :=
        rat_mul_le_mul_left htot (rat_pow_nonneg (by have := hh i; grind) d)
      grind
    -- Sum `A_i * μ ≤ h_i * ∑ A` (with strictness at `i = 0`) over all `i : Fin m`:
    have hsum_strict : sumFinRat m (fun i => A i * μ) < sumFinRat m (fun i => h i * sumFinRat m A) := by
      have hdiff_pos : 0 < sumFinRat m (fun i => h i * sumFinRat m A - A i * μ) := by
        have hsingle_le : sumFinRat m (fun i => if i = h0_idx then h h0_idx * sumFinRat m A - A h0_idx * μ else 0) ≤
            sumFinRat m (fun i => h i * sumFinRat m A - A i * μ) := by
          apply sumFinRat_le; intro i
          by_cases hi : i = h0_idx
          · subst hi; simp
          · simp [hi]; have := hlin_lt i; grind
        rw [sumFinRat_single] at hsingle_le
        have := hlin_lt h0_idx
        grind
      rw [sumFinRat_sub] at hdiff_pos
      grind
    rw [sumFinRat_mul_right, sumFinRat_mul_right] at hsum_strict
    have hrhs_le : sumFinRat m h * sumFinRat m A ≤ μ * sumFinRat m A :=
      rat_mul_le_mul_right hsum_h (by grind)
    grind

/-! ### Chord Convexity of `fApprox M` (Kim–Liu Eq. (12)) -/

/-- Convexity of `posPart`: `posPart (t * x + (1 - t) * y) ≤ t * posPart x + (1 - t) * posPart y`
    for `0 ≤ t ≤ 1`. -/
theorem posPart_convex {t x y : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    posPart (t * x + (1 - t) * y) ≤ t * posPart x + (1 - t) * posPart y := by
  have h1 : t * x ≤ t * posPart x := rat_mul_le_mul_left (le_posPart x) ht0
  have h2 : (1 - t) * y ≤ (1 - t) * posPart y := rat_mul_le_mul_left (le_posPart y) (by grind)
  have h3 : 0 ≤ t * posPart x + (1 - t) * posPart y := by
    have := Rat.mul_nonneg ht0 (posPart_nonneg x)
    have := Rat.mul_nonneg (by grind : 0 ≤ 1 - t) (posPart_nonneg y)
    grind
  unfold posPart at *
  split <;> grind

/-- Convexity of `u ↦ u^M` on `u ≥ 0` (`M ≥ 1`, `0 ≤ t ≤ 1`):
    `(t * x + (1 - t) * y)^M ≤ t * x^M + (1 - t) * y^M`. -/
theorem pow_convex_nonneg {M : Nat} (hM : 1 ≤ M) {t x y : Rat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (t * x + (1 - t) * y) ^ M ≤ t * x ^ M + (1 - t) * y ^ M := by
  cases M with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp only [Rat.pow_succ, Rat.pow_zero]
      grind
    | succ m =>
      have hh := holder_two_weighted_rat (m := m + 2) (by omega)
        (p1 := t) (p2 := 1 - t) (s1 := 1) (s2 := 1) (A := x) (B := y)
        ht0 (by grind) (by grind) (by grind) hx hy
      rw [rat_one_pow (m + 2 - 1), rat_one_pow (m + 2)] at hh
      have h1 : t * 1 * x + (1 - t) * 1 * y = t * x + (1 - t) * y := by grind
      have h2 : t * 1 + (1 - t) * 1 = 1 := by grind
      rw [h1, h2, rat_one_pow] at hh
      grind

/-- Convexity of `fApprox M` (`M ≥ 1`) over `Rat`. -/
theorem fApprox_convex {M : Nat} (hM : 1 ≤ M) {t u v : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    fApprox M (t * u + (1 - t) * v) ≤ t * fApprox M u + (1 - t) * fApprox M v := by
  unfold fApprox
  have hM_ne : (M : Rat) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  let xu := 1 + u / (M : Rat)
  let xv := 1 + v / (M : Rat)
  have hlin : 1 + (t * u + (1 - t) * v) / (M : Rat) = t * xu + (1 - t) * xv := by
    dsimp only [xu, xv]; grind
  rw [hlin]
  have hp := posPart_convex (x := xu) (y := xv) ht0 ht1
  have hpow1 := rat_pow_le_pow (posPart_nonneg (t * xu + (1 - t) * xv)) hp M
  have hpow2 := pow_convex_nonneg hM ht0 ht1 (posPart_nonneg xu) (posPart_nonneg xv)
  grind

/-- **Chord Convexity Lemma (Kim–Liu Section 5.3, Eq. (12)):**
    For `0 ≤ q' ≤ q < 1`, `M ≥ 1`, and any `η : Rat`,
    `q' * fApprox M η + (1 - q') * fApprox M (-q' * η / (1 - q')) ≤
     q  * fApprox M η + (1 - q)  * fApprox M (-q  * η / (1 - q))`. -/
theorem chord_convex_fApprox {M : Nat} (hM : 1 ≤ M) {q' q : Rat}
    (_hq'0 : 0 ≤ q') (hqq : q' ≤ q) (hq1 : q < 1) (η : Rat) :
    q' * fApprox M η + (1 - q') * fApprox M (-(q' * η) / (1 - q')) ≤
      q * fApprox M η + (1 - q) * fApprox M (-(q * η) / (1 - q)) := by
  have h1q'_pos : 0 < 1 - q' := by grind
  have h1q_pos : 0 < 1 - q := by grind
  let t := (q - q') / (1 - q')
  have ht0 : 0 ≤ t := rat_div_nonneg (by grind) h1q'_pos
  have ht1 : t ≤ 1 := (rat_div_le_iff h1q'_pos).mpr (by grind)
  have h1mt : 1 - t = (1 - q) / (1 - q') := by
    dsimp only [t]
    have : 1 - q' ≠ 0 := by grind
    grind
  have hcomb : t * η + (1 - t) * (-(q * η) / (1 - q)) = -(q' * η) / (1 - q') := by
    rw [h1mt]; dsimp only [t]
    have : 1 - q' ≠ 0 := by grind
    have : 1 - q ≠ 0 := by grind
    grind
  have hconv := fApprox_convex hM ht0 ht1 (u := η) (v := -(q * η) / (1 - q))
  rw [hcomb] at hconv
  have hmul := rat_mul_le_mul_left hconv (by grind : 0 ≤ 1 - q')
  rw [h1mt] at hmul
  have hring : (1 - q') * (t * fApprox M η + ((1 - q) / (1 - q')) * fApprox M (-(q * η) / (1 - q))) =
      (q - q') * fApprox M η + (1 - q) * fApprox M (-(q * η) / (1 - q)) := by
    dsimp only [t]
    have : 1 - q' ≠ 0 := by grind
    grind
  rw [hring] at hmul
  grind

/-- Jensen lower bound at `η`: `p_* * fApprox M η + (1 - p_*) * fApprox M (-p_* * η / (1 - p_*)) ≥ 1`
    for `0 ≤ p_* < 1` and `M ≥ 1`. -/
theorem phi_fApprox_ge_one {M : Nat} (hM : 1 ≤ M) {p_star : Rat}
    (hp0 : 0 ≤ p_star) (hp1 : p_star < 1) (η : Rat) :
    1 ≤ p_star * fApprox M η + (1 - p_star) * fApprox M (-(p_star * η) / (1 - p_star)) := by
  have h := chord_convex_fApprox hM (q' := 0) (q := p_star) (by grind) hp0 hp1 η
  have hf0 : fApprox M (-(0 * η) / (1 - 0)) = 1 := by
    unfold fApprox
    have h0 : 1 + (-(0 * η) / (1 - 0)) / (M : Rat) = 1 := by grind
    rw [h0, posPart_of_nonneg (by grind), rat_one_pow]
  rw [hf0] at h
  grind

end KimLiuRamsey
