import KimLiuRamsey.TwoColorBounds

/-!
# KimLiuRamsey.MulticolorBounds

Pure-kernel (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms)
formalization of Section 6 and Theorem 1.2 of Jaehoon Kim and Hong Liu,
*"Reading books with weights improves Ramsey upper bounds"* (`arXiv:2612.22375`, Dec 14, 2026):

- **Theorem 6.1 (`theorem_6_1_multicolor_weighted_induction`):** The $r$-color weighted-book
  induction with arbitrary designated red color `redCol : Fin r` and non-red partition
  subadditivity (`partition_subadditivity_multicolor`).
- **Definition 6.2 (`LevelAdmissible`)**, monotonicity (`levelAdmissible_mono`),
  $0$-admissibility of $(1, 1)$ (`zero_admissible_one_one`), and diagonal extraction at level $r$
  (`diagonal_multicolor_of_level_r`).
- **Theorem 6.3 (`theorem_6_3_level_step`):** Level-by-level induction from $(s - 1)$-admissibility
  to $s$-admissibility, formalized purely over $\mathbb{Q}$ with zero irrational roots.
- **Theorem 1.2 (`kim_liu_theorem_1_2_three_colors_24_24`, `kim_liu_theorem_1_2_four_colors_249_23`):**
  $R_3(k) \le 24.24^k$ and $R_4(k) \le 249.23^k$ for all sufficiently large $k$.
-/

namespace KimLiuRamsey

set_option exponentiation.threshold 16384

private theorem ite_true_eq {α : Sort _} {p : Prop} [Decidable p] (hp : p) {a b : α} :
    (if p then a else b) = a := by simp [hp]

private theorem ite_false_eq {α : Sort _} {p : Prop} [Decidable p] (hnp : ¬ p) {a b : α} :
    (if p then a else b) = b := by simp [hnp]

private theorem dite_true_eq {α : Sort _} {p : Prop} [Decidable p] (hp : p)
    {a : p → α} {b : ¬ p → α} :
    (if h : p then a h else b h) = a hp := by simp [hp]

private theorem dite_false_eq {α : Sort _} {p : Prop} [Decidable p] (hnp : ¬ p)
    {a : p → α} {b : ¬ p → α} :
    (if h : p then a h else b h) = b hnp := by simp [hnp]

/-! ## Section 1: Finite Sum/Product Splitting, Color Transposition, and Rational Power Bridges -/

def skipFin {r : Nat} (redCol : Fin r) (idx : Fin (r - 1)) : Fin r :=
  if idx.val < redCol.val then ⟨idx.val, by omega⟩ else ⟨idx.val + 1, by omega⟩

theorem skipFin_ne {r : Nat} (redCol : Fin r) (idx : Fin (r - 1)) :
    skipFin redCol idx ≠ redCol := by
  unfold skipFin
  intro heq
  have hv : (if idx.val < redCol.val then (⟨idx.val, by omega⟩ : Fin r) else ⟨idx.val + 1, by omega⟩).val =
      redCol.val := congrArg (fun x => x.val) heq
  by_cases hlt : idx.val < redCol.val
  · simp only [hlt, ↓reduceIte] at hv; omega
  · simp only [hlt, ↓reduceIte] at hv; omega

theorem skipFin_inj {r : Nat} (redCol : Fin r) {i j : Fin (r - 1)}
    (h : skipFin redCol i = skipFin redCol j) : i = j := by
  unfold skipFin at h
  have hv := congrArg (fun x => x.val) h
  by_cases hi : i.val < redCol.val <;> by_cases hj : j.val < redCol.val <;>
    simp only [hi, hj, ↓reduceIte] at hv <;> apply Fin.ext <;> omega

theorem skipFin_surj {r : Nat} (redCol c0 : Fin r) (hne : c0 ≠ redCol) :
    ∃ idx : Fin (r - 1), skipFin redCol idx = c0 := by
  have hval_ne : c0.val ≠ redCol.val := fun h => hne (Fin.ext h)
  by_cases hlt : c0.val < redCol.val
  · refine ⟨⟨c0.val, by omega⟩, ?_⟩
    unfold skipFin; simp only [hlt, ↓reduceIte]
  · refine ⟨⟨c0.val - 1, by omega⟩, ?_⟩
    unfold skipFin
    have hnot : ¬ (c0.val - 1 < redCol.val) := by omega
    simp only [hnot, ↓reduceIte]
    apply Fin.ext; dsimp only; omega

theorem sumFinRat_skipFin : ∀ {r : Nat} (_ : 1 ≤ r) (redCol : Fin r) (f : Fin r → Rat),
    sumFinRat (r - 1) (fun idx => f (skipFin redCol idx)) =
      sumFinRat r (fun i => if i = redCol then 0 else f i)
  | 0, hr, _, _ => by omega
  | 1, _, redCol, f => by
    have hr0 : redCol = ⟨0, by decide⟩ := by apply Fin.ext; have := redCol.isLt; omega
    subst hr0
    change sumFinRat 0 (fun idx => f (skipFin ⟨0, by decide⟩ idx)) =
      sumFinRat 1 (fun i => if i = ⟨0, by decide⟩ then 0 else f i)
    simp only [sumFinRat, ↓reduceIte]; grind only
  | k + 2, _, redCol, f => by
    by_cases hlast : redCol.val = k + 1
    · have hrc : redCol = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hlast
      subst hrc
      simp only [sumFinRat, ↓reduceIte]
      have hcongr : sumFinRat (k + 1) (fun idx : Fin (k + 1) =>
          f (skipFin (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) idx)) =
          sumFinRat (k + 1) (fun i : Fin (k + 1) =>
            if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
            then 0 else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply sumFinRat_congr; intro idx
        have hlt : idx.val < k + 1 := idx.isLt
        have hne : (⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ : Fin (k + 2)) ≠ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
          intro h; have hv := congrArg (fun x => x.val) h; dsimp only at hv; omega
        unfold skipFin; dsimp only
        simp [hlt, hne]
      change sumFinRat (k + 1) (fun idx => f (skipFin ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ idx)) =
        sumFinRat (k + 1) (fun i =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
          then 0 else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 0
      rw [hcongr]; grind only
    · have hlt_k1 : redCol.val < k + 1 := by have := redCol.isLt; omega
      let rc' : Fin (k + 1) := ⟨redCol.val, hlt_k1⟩
      have hne_last : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) ≠ redCol := by
        intro h; have hv := congrArg (fun x => x.val) h; dsimp only at hv; omega
      change sumFinRat (k + 1) (fun idx => f (skipFin redCol idx)) =
        sumFinRat (k + 1) (fun i =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = redCol
          then 0 else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        (if (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = redCol then 0 else f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
      simp only [hne_last, ↓reduceIte]
      change sumFinRat k (fun idx : Fin k => f (skipFin redCol ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩)) +
          f (skipFin redCol ⟨k, Nat.lt_succ_self k⟩) = _
      have hlast_skip : skipFin redCol ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
        unfold skipFin; dsimp only
        have hnot : ¬ (k < redCol.val) := by omega
        simp [hnot]
      have hinit_congr : sumFinRat k (fun idx : Fin k =>
          f (skipFin redCol ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩)) =
          sumFinRat ((k + 1) - 1) (fun idx : Fin ((k + 1) - 1) =>
            f ⟨(skipFin rc' idx).val, Nat.lt_succ_of_lt (skipFin rc' idx).isLt⟩) := by
        apply sumFinRat_congr; intro idx
        unfold skipFin; dsimp only [rc']
        by_cases h1 : idx.val < redCol.val <;> simp [h1]
      have ih := sumFinRat_skipFin (r := k + 1) (by omega) rc'
        (fun j : Fin (k + 1) => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      have hrhs_congr : sumFinRat (k + 1) (fun j : Fin (k + 1) =>
          if j = rc' then 0 else f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          sumFinRat (k + 1) (fun i : Fin (k + 1) =>
            if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = redCol
            then 0 else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply sumFinRat_congr; intro i
        by_cases hi : i.val = redCol.val
        · have h1 : i = rc' := Fin.ext hi
          have h2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) = redCol := Fin.ext hi
          rw [ite_true_eq h1, ite_true_eq h2]
        · have h1 : i ≠ rc' := fun h => hi (congrArg (fun x => x.val) h)
          have h2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 2)) ≠ redCol :=
            fun h => hi (congrArg (fun x => x.val) h)
          rw [ite_false_eq h1, ite_false_eq h2]
      rw [hlast_skip, hinit_congr, ih, hrhs_congr]

theorem sumFinRat_split_add (m : Nat) : ∀ (s : Nat) (f : Fin (m + s) → Rat),
    sumFinRat (m + s) f =
      sumFinRat m (fun i => f ⟨i.val, by omega⟩) +
      sumFinRat s (fun j => f ⟨m + j.val, by omega⟩)
  | 0, f => by
    simp only [Nat.add_zero, sumFinRat]
    have hcongr : sumFinRat m f = sumFinRat m (fun i => f ⟨i.val, i.isLt⟩) :=
      sumFinRat_congr (fun _ => rfl)
    rw [hcongr]; grind only
  | s' + 1, f => by
    change sumFinRat ((m + s') + 1) f =
      sumFinRat m (fun i => f ⟨i.val, by omega⟩) +
      (sumFinRat s' (fun j : Fin s' => f ⟨m + j.val, by omega⟩) + f ⟨m + s', by omega⟩)
    simp only [sumFinRat]
    rw [sumFinRat_split_add m s' (fun u : Fin (m + s') => f ⟨u.val, by omega⟩)]
    grind only

theorem sumFinRat_split_at {r : Nat} (m s : Nat) (h : m + s = r) (f : Fin r → Rat) :
    sumFinRat r f =
      sumFinRat m (fun i => f ⟨i.val, by omega⟩) +
      sumFinRat s (fun j => f ⟨m + j.val, by omega⟩) := by
  subst h; exact sumFinRat_split_add m s f

theorem prodFinRat_split_add (m : Nat) : ∀ (s : Nat) (f : Fin (m + s) → Rat),
    prodFinRat (m + s) f =
      prodFinRat m (fun i => f ⟨i.val, by omega⟩) *
      prodFinRat s (fun j => f ⟨m + j.val, by omega⟩)
  | 0, f => by
    simp only [Nat.add_zero, prodFinRat]
    have hcongr : prodFinRat m f = prodFinRat m (fun i => f ⟨i.val, i.isLt⟩) :=
      prodFinRat_congr (fun _ => rfl)
    rw [hcongr]; grind only
  | s' + 1, f => by
    change prodFinRat ((m + s') + 1) f =
      prodFinRat m (fun i => f ⟨i.val, by omega⟩) *
      (prodFinRat s' (fun j : Fin s' => f ⟨m + j.val, by omega⟩) * f ⟨m + s', by omega⟩)
    simp only [prodFinRat]
    rw [prodFinRat_split_add m s' (fun u : Fin (m + s') => f ⟨u.val, by omega⟩)]
    grind only

theorem prodFinRat_split_at {r : Nat} (m s : Nat) (h : m + s = r) (f : Fin r → Rat) :
    prodFinRat r f =
      prodFinRat m (fun i => f ⟨i.val, by omega⟩) *
      prodFinRat s (fun j => f ⟨m + j.val, by omega⟩) := by
  subst h; exact prodFinRat_split_add m s f

theorem prodFinRat_const_pow : ∀ (n : Nat) (x : Rat), prodFinRat n (fun _ => x) = x ^ n
  | 0, x => by simp [prodFinRat, Rat.pow_zero]
  | k + 1, x => by simp only [prodFinRat, prodFinRat_const_pow k x, Rat.pow_succ]

theorem prodFinRat_mul : ∀ (n : Nat) (f g : Fin n → Rat),
    prodFinRat n (fun i => f i * g i) = prodFinRat n f * prodFinRat n g
  | 0, _, _ => by simp [prodFinRat]
  | k + 1, f, g => by
    simp only [prodFinRat, prodFinRat_mul k]
    grind only

theorem prodFinRat_pow : ∀ (n : Nat) (f : Fin n → Rat) (d : Nat),
    (prodFinRat n f) ^ d = prodFinRat n (fun i => f i ^ d)
  | 0, _, d => by simp [prodFinRat, rat_one_pow]
  | k + 1, f, d => by
    simp only [prodFinRat]
    rw [rat_mul_pow, prodFinRat_pow k]

theorem prodFinRat_pos : ∀ {n : Nat} {f : Fin n → Rat}, (∀ i, 0 < f i) → 0 < prodFinRat n f
  | 0, _, _ => by simp only [prodFinRat]; grind only
  | k + 1, f, hf => by
    simp only [prodFinRat]
    exact Rat.mul_pos (prodFinRat_pos (fun i => hf _)) (hf _)

theorem prodFinRat_le : ∀ {n : Nat} {f g : Fin n → Rat},
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) → prodFinRat n f ≤ prodFinRat n g
  | 0, _, _, _, _ => by simp only [prodFinRat]; exact Rat.le_refl
  | k + 1, f, g, hf, hfg => by
    simp only [prodFinRat]
    have h1 := prodFinRat_le
      (f := fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (g := fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := hfg ⟨k, Nat.lt_succ_self k⟩
    have hg_nn : 0 ≤ g ⟨k, Nat.lt_succ_self k⟩ :=
      Rat.le_trans (hf ⟨k, Nat.lt_succ_self k⟩) h2
    exact rat_mul_le_mul h1 h2
      (prodFinRat_nonneg (fun i : Fin k => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) hg_nn

theorem prodFinRat_le_one {n : Nat} {f : Fin n → Rat}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) : prodFinRat n f ≤ 1 := by
  have h := prodFinRat_le hf0 hf1
  rw [prodFinRat_const_pow, rat_one_pow] at h
  exact h

theorem prodFinRat_decr_at : ∀ {r : Nat} (f : Fin r → Rat) (e : Fin r → Nat) (i0 : Fin r)
    (_ : 1 ≤ e i0),
    prodFinRat r (fun i => f i ^ e i) =
      f i0 * prodFinRat r (fun i => f i ^ (if i = i0 then e i - 1 else e i))
  | 0, _, _, i0, _ => Fin.elim0 i0
  | k + 1, f, e, i0, he => by
    simp only [prodFinRat]
    by_cases hlast : i0 = ⟨k, Nat.lt_succ_self k⟩
    · subst hlast
      simp only [↓reduceIte]
      have hcongr : prodFinRat k (fun j : Fin k =>
          f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ^ e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          prodFinRat k (fun j : Fin k =>
            f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ^
              (if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩
               then e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ - 1
               else e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) := by
        apply prodFinRat_congr; intro j
        have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have hv := congrArg (fun x => x.val) h; dsimp only at hv; omega
        simp [hne]
      have hpow := rat_pow_pred_mul (f ⟨k, Nat.lt_succ_self k⟩) he
      rw [hcongr, hpow]; grind only
    · simp only [Ne.symm hlast, ↓reduceIte]
      have hi0_lt : i0.val < k := by
        have hne_val : i0.val ≠ k := fun hv => hlast (Fin.ext hv)
        have := i0.isLt; omega
      let i0' : Fin k := ⟨i0.val, hi0_lt⟩
      have he' : 1 ≤ e ⟨i0'.val, Nat.lt_succ_of_lt i0'.isLt⟩ := he
      have ih := prodFinRat_decr_at
        (fun j : Fin k => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j : Fin k => e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        i0' he'
      have hcongr : prodFinRat k (fun j : Fin k =>
          f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ^
            (if j = i0' then e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ - 1
             else e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
          prodFinRat k (fun j : Fin k =>
            f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ^
              (if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) = i0
               then e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ - 1
               else e ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) := by
        apply prodFinRat_congr; intro j
        by_cases hj : j.val = i0.val
        · have h1 : j = i0' := Fin.ext hj
          have h2 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) = i0 := Fin.ext hj
          rw [ite_true_eq h1, ite_true_eq h2]
        · have h1 : j ≠ i0' := fun h => hj (congrArg (fun x => x.val) h)
          have h2 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) ≠ i0 :=
            fun h => hj (congrArg (fun x => x.val) h)
          rw [ite_false_eq h1, ite_false_eq h2]
      have hfi0 : f ⟨i0'.val, Nat.lt_succ_of_lt i0'.isLt⟩ = f i0 := by
        have heq : (⟨i0'.val, Nat.lt_succ_of_lt i0'.isLt⟩ : Fin (k + 1)) = i0 := Fin.ext rfl
        rw [heq]
      rw [ih, hcongr, hfi0]; grind only

theorem sumFinRat_const_except {s : Nat} (hs : 1 ≤ s) (redIdx : Fin s) (h : Rat) :
    sumFinRat s (fun j => if j = redIdx then 0 else h) = (((s - 1 : Nat) : Rat)) * h := by
  have htot : sumFinRat s (fun j => (if j = redIdx then 0 else h) + (if j = redIdx then h else 0)) =
      sumFinRat s (fun _ => h) := by
    apply sumFinRat_congr; intro j; by_cases hj : j = redIdx <;> simp only [hj, ↓reduceIte] <;> grind only
  rw [sumFinRat_add, sumFinRat_single, sumFinRat_const] at htot
  have hcast : (s : Rat) = (((s - 1 : Nat) : Rat)) + 1 := by
    have hnat : s = (s - 1) + 1 := by omega
    conv => lhs; rw [hnat]
    exact_mod_cast rfl
  rw [hcast] at htot
  grind only

theorem prodFinRat_const_except : ∀ {s : Nat} (_ : 1 ≤ s) (redIdx : Fin s) (x : Rat),
    prodFinRat s (fun j => if j = redIdx then 1 else x) = x ^ (s - 1)
  | 0, hs, _, _ => by omega
  | 1, _, redIdx, x => by
    have hr0 : redIdx = ⟨0, by decide⟩ := by apply Fin.ext; have := redIdx.isLt; omega
    subst hr0
    simp [prodFinRat, Rat.pow_zero]
  | k + 2, _, redIdx, x => by
    change prodFinRat (k + 1) (fun j : Fin (k + 1) =>
        if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 2)) = redIdx then 1 else x) *
      (if (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = redIdx then 1 else x) = x ^ (k + 2 - 1)
    by_cases hlast : redIdx = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    · subst hlast
      simp only [↓reduceIte]
      have hcongr : prodFinRat (k + 1) (fun j : Fin (k + 1) =>
          if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 2)) = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
          then 1 else x) = prodFinRat (k + 1) (fun _ => x) := by
        apply prodFinRat_congr; intro j
        have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 2)) ≠ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
          intro h; have hv := congrArg (fun x => x.val) h; dsimp only at hv; omega
        simp [hne]
      rw [hcongr, prodFinRat_const_pow]
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub]; grind only
    · simp only [Ne.symm hlast, ↓reduceIte]
      have hlt : redIdx.val < k + 1 := by
        have hne_val : redIdx.val ≠ k + 1 := fun hv => hlast (Fin.ext hv)
        have := redIdx.isLt; omega
      let r' : Fin (k + 1) := ⟨redIdx.val, hlt⟩
      have hcongr : prodFinRat (k + 1) (fun j : Fin (k + 1) =>
          if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 2)) = redIdx then 1 else x) =
          prodFinRat (k + 1) (fun j : Fin (k + 1) => if j = r' then 1 else x) := by
        apply prodFinRat_congr; intro j
        by_cases hj : j.val = redIdx.val
        · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 2)) = redIdx := Fin.ext hj
          have h2 : j = r' := Fin.ext hj
          rw [ite_true_eq h1, ite_true_eq h2]
        · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 2)) ≠ redIdx :=
            fun h => hj (congrArg (fun u => u.val) h)
          have h2 : j ≠ r' := fun h => hj (congrArg (fun u => u.val) h)
          rw [ite_false_eq h1, ite_false_eq h2]
      rw [hcongr, prodFinRat_const_except (by omega : 1 ≤ k + 1) r' x]
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 2 - 1 = k + 1 := by omega
      rw [hsub1, hsub2, Rat.pow_succ]

/-- Transposition of two colors `c1, c2 : Fin r` in an `r`-coloring of `K_N`. -/
def swapFin {r : Nat} (c1 c2 x : Fin r) : Fin r :=
  if x = c1 then c2 else if x = c2 then c1 else x

theorem swapFin_invol {r : Nat} (c1 c2 x : Fin r) :
    swapFin c1 c2 (swapFin c1 c2 x) = x := by
  unfold swapFin
  by_cases h1 : x = c1
  · subst h1; simp
  · by_cases h2 : x = c2
    · subst h2; simp [h1]
    · simp [h1, h2]

def swapColors {r N : Nat} (c1 c2 : Fin r) (col : EdgeColoring r N) : EdgeColoring r N where
  col u v := swapFin c1 c2 (col.col u v)
  symm u v := by rw [col.symm u v]

theorem hasMonoClique_of_swapColors {r N k : Nat} (c1 c2 i : Fin r) (col : EdgeColoring r N)
    (h : HasMonoClique (swapColors c1 c2 col) i k) :
    HasMonoClique col (swapFin c1 c2 i) k := by
  obtain ⟨f, hmem, hinj, hcol⟩ := h
  refine ⟨f, hmem, hinj, ?_⟩
  intro u v huv
  have h1 := hcol u v huv
  dsimp only [swapColors] at h1
  have h2 := congrArg (swapFin c1 c2) h1
  rw [swapFin_invol] at h2
  exact h2

/-- Total ordered edges summed across all `r` color graphs of `col : EdgeColoring r N` equals `N * (N - 1)`. -/
theorem sum_orderedRedEdges_colors {r N : Nat} (col : EdgeColoring r N) :
    sumFinNat r (fun c0 => orderedRedEdges (colorGraph col c0)) = N * (N - 1) := by
  unfold orderedRedEdges
  rw [sumFinNat_swap]
  have hrow : ∀ u : Fin N,
      sumFinNat r (fun c0 => sumFinNat N (fun v => if (colorGraph col c0).adj u v then 1 else 0)) = N - 1 := by
    intro u
    rw [sumFinNat_swap]
    have hpair : ∀ v : Fin N,
        sumFinNat r (fun c0 => if (colorGraph col c0).adj u v then 1 else 0) =
        if v = u then 0 else 1 := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        have h0 : (fun c0 : Fin r => if (colorGraph col c0).adj v v then 1 else 0) = fun _ => 0 := by
          funext c0; simp [(colorGraph col c0).loopless v]
        rw [h0, sumFinNat_const, Nat.mul_zero]; simp
      · have huv : u ≠ v := fun h => hvu h.symm
        simp only [hvu, ↓reduceIte]
        have hrew : (fun c0 : Fin r => if (colorGraph col c0).adj u v then 1 else 0) =
            (fun c0 : Fin r => if c0 = col.col u v then 1 else 0) := by
          funext c0; unfold colorGraph; dsimp only
          by_cases hc : col.col u v = c0
          · subst hc; simp [huv]
          · have hc' : c0 ≠ col.col u v := fun h => hc h.symm
            simp [huv, hc, hc']
        rw [hrew, sumFinNat_single]
    rw [sumFinNat_congr hpair]
    have htot : sumFinNat N (fun v : Fin N => (if v = u then 0 else 1) + (if v = u then 1 else 0)) = N := by
      have h1 : (fun v : Fin N => (if v = u then 0 else 1) + (if v = u then 1 else 0)) = fun _ => 1 := by
        funext v; by_cases h : v = u <;> simp [h]
      rw [h1, sumFinNat_const, Nat.mul_one]
    rw [sumFinNat_add, sumFinNat_single] at htot
    omega
  rw [sumFinNat_congr hrow, sumFinNat_const]

theorem sum_graphRedDensity_colors {r N : Nat} (hN : 2 ≤ N) (col : EdgeColoring r N) :
    sumFinRat r (fun c0 => graphRedDensity (colorGraph col c0)) = 1 := by
  unfold graphRedDensity
  have hden_nat : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
  have hden_pos : (0 : Rat) < ((N * (N - 1) : Nat) : Rat) := by exact_mod_cast hden_nat
  have hden_ne : ((N * (N - 1) : Nat) : Rat) ≠ 0 := by grind only
  have hmul : sumFinRat r (fun c0 =>
      ((orderedRedEdges (colorGraph col c0) : Nat) : Rat) / ((N * (N - 1) : Nat) : Rat)) *
      ((N * (N - 1) : Nat) : Rat) = ((N * (N - 1) : Nat) : Rat) := by
    rw [← sumFinRat_mul_right]
    have hcan : ∀ c0 : Fin r,
        (((orderedRedEdges (colorGraph col c0) : Nat) : Rat) / ((N * (N - 1) : Nat) : Rat)) *
          ((N * (N - 1) : Nat) : Rat) = ((orderedRedEdges (colorGraph col c0) : Nat) : Rat) :=
      fun _ => rat_div_mul_cancel hden_ne
    rw [sumFinRat_congr hcan, ← sumFinNat_toRat, sum_orderedRedEdges_colors]
  grind only

theorem rat_pow_le_mul_pow_of_nat
    (tn td eT sn sd eS mn md eM : Nat)
    (htd : 0 < td) (hsd : 0 < sd) (hmd : 0 < md)
    (hnat : tn ^ eT * (sd ^ eS * md ^ eM) ≤ td ^ eT * (sn ^ eS * mn ^ eM)) :
    ((tn : Rat) / (td : Rat)) ^ eT ≤
      ((sn : Rat) / (sd : Rat)) ^ eS * ((mn : Rat) / (md : Rat)) ^ eM := by
  have htd_pos : (0 : Rat) < (td : Rat) := by exact_mod_cast htd
  have hsd_pos : (0 : Rat) < (sd : Rat) := by exact_mod_cast hsd
  have hmd_pos : (0 : Rat) < (md : Rat) := by exact_mod_cast hmd
  rw [rat_div_pow (tn : Rat) (td : Rat) (by grind only) eT,
      rat_div_pow (sn : Rat) (sd : Rat) (by grind only) eS,
      rat_div_pow (mn : Rat) (md : Rat) (by grind only) eM]
  have htd_p : (0 : Rat) < (td : Rat) ^ eT := rat_pow_pos htd_pos eT
  have hsd_p : (0 : Rat) < (sd : Rat) ^ eS := rat_pow_pos hsd_pos eS
  have hmd_p : (0 : Rat) < (md : Rat) ^ eM := rat_pow_pos hmd_pos eM
  rw [rat_div_le_iff htd_p]
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos hsd_p hmd_p)
  have hs_ne : (sd : Rat) ^ eS ≠ 0 := by grind only
  have hm_ne : (md : Rat) ^ eM ≠ 0 := by grind only
  have hrhs_eq : ((((sn : Rat) ^ eS / (sd : Rat) ^ eS) * ((mn : Rat) ^ eM / (md : Rat) ^ eM)) *
      (td : Rat) ^ eT) * ((sd : Rat) ^ eS * (md : Rat) ^ eM) =
      (td : Rat) ^ eT * ((sn : Rat) ^ eS * (mn : Rat) ^ eM) := by
    grind only
  rw [hrhs_eq]
  have hcast : ((tn ^ eT * (sd ^ eS * md ^ eM) : Nat) : Rat) ≤
      ((td ^ eT * (sn ^ eS * mn ^ eM) : Nat) : Rat) := by exact_mod_cast hnat
  have hc1 : ((tn ^ eT * (sd ^ eS * md ^ eM) : Nat) : Rat) =
      (tn : Rat) ^ eT * ((sd : Rat) ^ eS * (md : Rat) ^ eM) := by exact_mod_cast rfl
  have hc2 : ((td ^ eT * (sn ^ eS * mn ^ eM) : Nat) : Rat) =
      (td : Rat) ^ eT * ((sn : Rat) ^ eS * (mn : Rat) ^ eM) := by exact_mod_cast rfl
  rw [hc1, hc2] at hcast
  exact hcast

theorem rat_pow_le_Bprime_of_nat
    (bn bd wd bpn bpd wsum ln ld hn hd wn sm1 : Nat)
    (hbd : 0 < bd) (hbpd : 0 < bpd) (hld : 0 < ld) (hhd : 0 < hd)
    (hnat : bn ^ wd * (bpd ^ wsum * (ld ^ wd * (hd ^ wn) ^ sm1)) ≤
            bd ^ wd * (bpn ^ wsum * (ln ^ wd * (hn ^ wn) ^ sm1))) :
    ((bn : Rat) / (bd : Rat)) ^ wd ≤
      ((bpn : Rat) / (bpd : Rat)) ^ wsum *
        (((ln : Rat) / (ld : Rat)) ^ wd * (((hn : Rat) / (hd : Rat)) ^ wn) ^ sm1) := by
  have hbd_pos : (0 : Rat) < (bd : Rat) := by exact_mod_cast hbd
  have hbpd_pos : (0 : Rat) < (bpd : Rat) := by exact_mod_cast hbpd
  have hld_pos : (0 : Rat) < (ld : Rat) := by exact_mod_cast hld
  have hhd_pos : (0 : Rat) < (hd : Rat) := by exact_mod_cast hhd
  have hhd_wn_ne : (hd : Rat) ^ wn ≠ 0 := by
    have := rat_pow_pos hhd_pos wn
    grind only
  rw [rat_div_pow (bn : Rat) (bd : Rat) (by grind only) wd,
      rat_div_pow (bpn : Rat) (bpd : Rat) (by grind only) wsum,
      rat_div_pow (ln : Rat) (ld : Rat) (by grind only) wd,
      rat_div_pow (hn : Rat) (hd : Rat) (by grind only) wn,
      rat_div_pow ((hn : Rat) ^ wn) ((hd : Rat) ^ wn) hhd_wn_ne sm1]
  have hbd_p : (0 : Rat) < (bd : Rat) ^ wd := rat_pow_pos hbd_pos wd
  have hbpd_p : (0 : Rat) < (bpd : Rat) ^ wsum := rat_pow_pos hbpd_pos wsum
  have hld_p : (0 : Rat) < (ld : Rat) ^ wd := rat_pow_pos hld_pos wd
  have hhd_p : (0 : Rat) < ((hd : Rat) ^ wn) ^ sm1 := rat_pow_pos (rat_pow_pos hhd_pos wn) sm1
  rw [rat_div_le_iff hbd_p]
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos hbpd_p (Rat.mul_pos hld_p hhd_p))
  have hbpd_ne : (bpd : Rat) ^ wsum ≠ 0 := by grind only
  have hld_ne : (ld : Rat) ^ wd ≠ 0 := by grind only
  have hhd_p_ne : ((hd : Rat) ^ wn) ^ sm1 ≠ 0 := by grind only
  have hrhs_eq : ((((bpn : Rat) ^ wsum / (bpd : Rat) ^ wsum) *
      (((ln : Rat) ^ wd / (ld : Rat) ^ wd) * (((hn : Rat) ^ wn) ^ sm1 / ((hd : Rat) ^ wn) ^ sm1))) *
      (bd : Rat) ^ wd) * ((bpd : Rat) ^ wsum * ((ld : Rat) ^ wd * ((hd : Rat) ^ wn) ^ sm1)) =
      (bd : Rat) ^ wd * ((bpn : Rat) ^ wsum * ((ln : Rat) ^ wd * ((hn : Rat) ^ wn) ^ sm1)) := by
    grind only
  rw [hrhs_eq]
  have hcast : ((bn ^ wd * (bpd ^ wsum * (ld ^ wd * (hd ^ wn) ^ sm1)) : Nat) : Rat) ≤
      ((bd ^ wd * (bpn ^ wsum * (ln ^ wd * (hn ^ wn) ^ sm1)) : Nat) : Rat) := by exact_mod_cast hnat
  have hc1 : ((bn ^ wd * (bpd ^ wsum * (ld ^ wd * (hd ^ wn) ^ sm1)) : Nat) : Rat) =
      (bn : Rat) ^ wd * ((bpd : Rat) ^ wsum * ((ld : Rat) ^ wd * ((hd : Rat) ^ wn) ^ sm1)) := by
    exact_mod_cast rfl
  have hc2 : ((bd ^ wd * (bpn ^ wsum * (ln ^ wd * (hn ^ wn) ^ sm1)) : Nat) : Rat) =
      (bd : Rat) ^ wd * ((bpn : Rat) ^ wsum * ((ln : Rat) ^ wd * ((hn : Rat) ^ wn) ^ sm1)) := by
    exact_mod_cast rfl
  rw [hc1, hc2] at hcast
  exact hcast

/-! ## Section 2: Theorem 6.1 (`theorem_6_1_multicolor_weighted_induction`, Kim–Liu Section 6.1) -/

/-- Inductive pivot loop for $r$-color weighted-book induction (Theorem 6.1):
    given `Y` containing no non-red `K_{ell_i}`, iterates `claim_5_1_pivot_dichotomy` and
    `partition_subadditivity_multicolor` until either a color reaches remaining size `0`
    or `target < |Y'|^c.d1` (where `Y'` completes the red clique). -/
theorem multicolor_weighted_loop {r N : Nat} (hr : 2 ≤ r)
    (c : KappaCert) (col : EdgeColoring r N) (redCol : Fin r)
    {Y : Fin N → Bool} {C : Rat} (hC_pos : 0 < C)
    {k : Nat} {h : Fin r → Rat}
    (hh_pos : ∀ i, i ≠ redCol → 0 < h i)
    (hh_sum : sumFinRat r (fun i => if i = redCol then 0 else h i) ≤ c.mu)
    (hW1_red : ∀ (j : Nat) (Y' : Fin N → Bool), 1 ≤ j → j ≤ k → SubMask Y' Y →
      C ≤ ((maskCard Y' : Nat) : Rat) * c.lam ^ j → HasMonoCliqueIn col Y' redCol j) :
    ∀ (fuel : Nat) {X' Y' : Fin N → Bool} {ell_rem : Fin r → Nat},
      maskCard X' ≤ fuel →
      DisjointMask X' Y' →
      SubMask Y' Y →
      ell_rem redCol ≤ k →
      HasPotentialAtLeast (colorGraph col redCol) c.p_star c.d1 c.d2 X' Y'
        (C ^ c.d1 / ((c.lam ^ c.d1) ^ ell_rem redCol *
          prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell_rem i))) →
      HasMonoCliqueIn col (fun u => X' u || Y' u) redCol (ell_rem redCol) ∨
      (∃ i : Fin r, i ≠ redCol ∧ HasMonoCliqueIn col X' i (ell_rem i))
  | 0, X', Y', ell_rem, hfuel, _, _, _, hpot => by
      by_cases hred0 : ell_rem redCol = 0
      · left
        rw [hred0, hasMonoCliqueIn_iff_colorGraph]
        exact hasCliqueIn_zero _ _
      · exfalso
        have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
        obtain ⟨u, _, hu, _, _⟩ := hpot
        have hpos := maskCard_pos_of_isProfile (by omega : 1 ≤ c.d1) hu
        omega
  | fuel + 1, X', Y', ell_rem, hfuel, hdisj, hY'Y, hk_le, hpot => by
      by_cases hred0 : ell_rem redCol = 0
      · left
        rw [hred0, hasMonoCliqueIn_iff_colorGraph]
        exact hasCliqueIn_zero _ _
      · by_cases hnr0 : ∃ i : Fin r, i ≠ redCol ∧ ell_rem i = 0
        · obtain ⟨i0, hi0_ne, hi0_z⟩ := hnr0
          right
          refine ⟨i0, hi0_ne, ?_⟩
          rw [hi0_z, hasMonoCliqueIn_iff_colorGraph]
          exact hasCliqueIn_zero _ _
        · have hred_pos : 1 ≤ ell_rem redCol := by omega
          have hnr_pos : ∀ i : Fin r, i ≠ redCol → 1 ≤ ell_rem i := fun i hi =>
            Classical.byContradiction fun h0 => hnr0 ⟨i, hi, by omega⟩
          have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
          have hd2 : 2 ≤ c.d2 := kappaCert_d2_ge_two c
          have hmu0 : 0 < c.mu := c.h_param.2.2.1
          have hmu1 : c.mu < 1 := c.h_param.2.2.2.1
          have hlam0 : 0 < c.lam := c.h_param.2.2.2.2.1
          let G := colorGraph col redCol
          let P_nr := prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell_rem i)
          let target := C ^ c.d1 / ((c.lam ^ c.d1) ^ ell_rem redCol * P_nr)
          change HasPotentialAtLeast G c.p_star c.d1 c.d2 X' Y' target at hpot
          -- Note `0 < h i ≤ c.mu < 1` for `i ≠ redCol`, so `0 < P_nr ≤ 1`:
          have hh_le_mu : ∀ i : Fin r, i ≠ redCol → h i ≤ c.mu := by
            intro i hi
            have hsingle : sumFinRat r (fun j => if j = i then h i else 0) ≤
                sumFinRat r (fun j => if j = redCol then 0 else h j) := by
              apply sumFinRat_le; intro j
              by_cases hj : j = i
              · subst hj; simp only [↓reduceIte, hi]; exact Rat.le_refl
              · simp only [hj, ↓reduceIte]
                by_cases hjr : j = redCol
                · simp only [hjr, ↓reduceIte]; exact Rat.le_refl
                · simp only [hjr, ↓reduceIte]
                  have := hh_pos j hjr
                  grind only
            rw [sumFinRat_single] at hsingle
            exact Rat.le_trans hsingle hh_sum
          have hP_pos : 0 < P_nr := by
            dsimp only [P_nr]
            apply prodFinRat_pos; intro i
            by_cases hi : i = redCol
            · simp only [hi, ↓reduceIte]; grind only
            · simp only [hi, ↓reduceIte]
              exact rat_pow_pos (rat_pow_pos (hh_pos i hi) c.d2) (ell_rem i)
          have hP_le1 : P_nr ≤ 1 := by
            dsimp only [P_nr]
            apply prodFinRat_le_one
            · intro i
              by_cases hi : i = redCol
              · simp only [hi, ↓reduceIte]; grind only
              · simp only [hi, ↓reduceIte]
                have := hh_pos i hi
                exact rat_pow_nonneg (rat_pow_nonneg (by grind only) c.d2) (ell_rem i)
            · intro i
              by_cases hi : i = redCol
              · simp only [hi, ↓reduceIte]; exact Rat.le_refl
              · simp only [hi, ↓reduceIte]
                have hhi0 := hh_pos i hi
                have hhi_le1 : h i ≤ 1 := by have := hh_le_mu i hi; grind only
                exact rat_pow_le_one
                  (rat_pow_nonneg (by grind only) c.d2)
                  (rat_pow_le_one (by grind only) hhi_le1 c.d2)
                  (ell_rem i)
          have hlam_pow_pos : 0 < (c.lam ^ c.d1) ^ ell_rem redCol :=
            rat_pow_pos (rat_pow_pos hlam0 c.d1) _
          have htarget_pos : 0 < target :=
            rat_div_pos (rat_pow_pos hC_pos c.d1) (Rat.mul_pos hlam_pow_pos hP_pos)
          by_cases hY_le : ((maskCard Y' : Nat) : Rat) ^ c.d1 ≤ target
          · obtain ⟨v, hX'v, hstep⟩ := claim_5_1_pivot_dichotomy c G hdisj hY_le hpot
            cases hstep with
            | inl hBlue =>
              -- Partition `X_B = blueNbrMask G X' v` into `r - 1` non-red color neighborhoods:
              let X_B := blueNbrMask G X' v
              have hXB_sub : SubMask X_B X' := fun x hx => by
                dsimp only [X_B, blueNbrMask] at hx; simp only [Bool.and_eq_true] at hx; exact hx.1.1
              have hXB_not_v : X_B v = false := by
                dsimp only [X_B, blueNbrMask]; simp
              let X_part : Fin (r - 1) → Fin N → Bool := fun idx x =>
                X' x && decide (x ≠ v) && decide (col.col v x = skipFin redCol idx)
              have hpart_sub : ∀ idx : Fin (r - 1), SubMask (X_part idx) X_B := by
                intro idx x hx
                dsimp only [X_part] at hx
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
                have hne_rc : col.col v x ≠ redCol := by
                  rw [hx.2]; exact skipFin_ne redCol idx
                dsimp only [X_B, blueNbrMask, G, colorGraph]
                have hne_vx : v ≠ x := fun h => hx.1.2 h.symm
                simp [hx.1.1, hx.1.2, hne_vx, hne_rc]
              have hpart_disj : ∀ (i1 i2 : Fin (r - 1)) (x : Fin N),
                  X_part i1 x = true → X_part i2 x = true → i1 = i2 := by
                intro i1 i2 x h1 h2
                dsimp only [X_part] at h1 h2
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
                have heq : skipFin redCol i1 = skipFin redCol i2 := h1.2.symm.trans h2.2
                exact skipFin_inj redCol heq
              have hpart_cov : ∀ x : Fin N, X_B x = true → ∃ idx : Fin (r - 1), X_part idx x = true := by
                intro x hx
                dsimp only [X_B, blueNbrMask, G, colorGraph] at hx
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
                have hne_vx : v ≠ x := fun h => hx.1.2 h.symm
                have hne_rc : col.col v x ≠ redCol := by
                  intro hrc
                  have hadj : (decide (v ≠ x) && decide (col.col v x = redCol)) = true := by
                    simp [hne_vx, hrc]
                  rw [hx.2] at hadj; contradiction
                obtain ⟨idx, hidx⟩ := skipFin_surj redCol (col.col v x) hne_rc
                refine ⟨idx, ?_⟩
                dsimp only [X_part]
                simp [hx.1.1, hx.1.2, hidx]
              have hsum_skip : sumFinRat (r - 1) (fun idx => h (skipFin redCol idx)) ≤ c.mu := by
                rw [sumFinRat_skipFin (by omega : 1 ≤ r) redCol h]
                exact hh_sum
              obtain ⟨idx_win, hpot_win⟩ := partition_subadditivity_multicolor
                (by omega : 1 ≤ r - 1) G c.p_star hd1 hd2 X_B Y' X_part
                hpart_sub hpart_disj hpart_cov
                (fun idx => hh_pos (skipFin redCol idx) (skipFin_ne redCol idx))
                hmu0 htarget_pos hsum_skip hBlue
              let i_win := skipFin redCol idx_win
              have hi_win_ne : i_win ≠ redCol := skipFin_ne redCol idx_win
              let ell_next : Fin r → Nat := fun i => if i = i_win then ell_rem i - 1 else ell_rem i
              have hXwin_sub : SubMask (X_part idx_win) X' :=
                fun x hx => hXB_sub x (hpart_sub idx_win x hx)
              have hcard_lt : maskCard (X_part idx_win) < maskCard X' :=
                maskCard_strict_lt hXwin_sub hX'v (by
                  cases h1 : X_part idx_win v
                  · rfl
                  · have := hpart_sub idx_win v h1; rw [hXB_not_v] at this; contradiction)
              have hdisj_win : DisjointMask (X_part idx_win) Y' :=
                fun x hx => hdisj x (hXwin_sub x hx)
              have hell_red_eq : ell_next redCol = ell_rem redCol := by
                dsimp only [ell_next]; simp [Ne.symm hi_win_ne]
              -- Rewrite `(h i_win)^c.d2 * target` as the new target for `ell_next`:
              have hP_decr : P_nr = (h i_win ^ c.d2) *
                  prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell_next i) := by
                dsimp only [P_nr]
                let base_fn : Fin r → Rat := fun i => if i = redCol then 1 else h i ^ c.d2
                have hrew1 : (fun i : Fin r => if i = redCol then 1 else (h i ^ c.d2) ^ ell_rem i) =
                    (fun i : Fin r => base_fn i ^ ell_rem i) := by
                  funext i; dsimp only [base_fn]
                  by_cases hi : i = redCol
                  · simp [hi, rat_one_pow]
                  · simp [hi]
                have hrew2 : (fun i : Fin r => if i = redCol then 1 else (h i ^ c.d2) ^ ell_next i) =
                    (fun i : Fin r => base_fn i ^ (if i = i_win then ell_rem i - 1 else ell_rem i)) := by
                  funext i; dsimp only [base_fn, ell_next]
                  by_cases hi : i = redCol
                  · simp [hi, rat_one_pow]
                  · simp [hi]
                rw [hrew1, hrew2]
                have hdec := prodFinRat_decr_at base_fn ell_rem i_win (hnr_pos i_win hi_win_ne)
                have hbi : base_fn i_win = h i_win ^ c.d2 := by dsimp only [base_fn]; simp [hi_win_ne]
                rw [hbi] at hdec
                exact hdec
              have htarget_next : h i_win ^ c.d2 * target =
                  C ^ c.d1 / ((c.lam ^ c.d1) ^ ell_next redCol *
                    prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell_next i)) := by
                dsimp only [target]
                rw [hP_decr, hell_red_eq]
                have hhi_ne : h i_win ^ c.d2 ≠ 0 := by
                  have := rat_pow_pos (hh_pos i_win hi_win_ne) c.d2
                  grind only
                have hassoc : (c.lam ^ c.d1) ^ ell_rem redCol *
                    (h i_win ^ c.d2 * prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell_next i)) =
                    h i_win ^ c.d2 * ((c.lam ^ c.d1) ^ ell_rem redCol *
                      prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell_next i)) := by
                  grind only
                rw [hassoc]
                exact rat_div_cancel_left_factor hhi_ne
              change HasPotentialAtLeast G c.p_star c.d1 c.d2 (X_part idx_win) Y' (h i_win ^ c.d2 * target) at hpot_win
              rw [htarget_next] at hpot_win
              have ih := multicolor_weighted_loop hr c col redCol hC_pos hh_pos hh_sum hW1_red fuel
                (by omega : maskCard (X_part idx_win) ≤ fuel) hdisj_win hY'Y
                (by rw [hell_red_eq]; exact hk_le) hpot_win
              cases ih with
              | inl hRedCl =>
                left
                rw [hell_red_eq] at hRedCl
                rw [hasMonoCliqueIn_iff_colorGraph] at hRedCl ⊢
                refine hasCliqueIn_mono ?_ hRedCl
                intro u hu; simp only [Bool.or_eq_true] at hu ⊢
                cases hu with
                | inl h1 => exact Or.inl (hXwin_sub u h1)
                | inr h2 => exact Or.inr h2
              | inr hNrCl =>
                obtain ⟨i_found, hi_ne, hcl_found⟩ := hNrCl
                right
                refine ⟨i_found, hi_ne, ?_⟩
                by_cases hsame : i_found = i_win
                · have hsub_eq : ell_next i_found + 1 = ell_rem i_found := by
                    dsimp only [ell_next]; simp only [hsame, ↓reduceIte]
                    have := hnr_pos i_win hi_win_ne; omega
                  have hext := hasMonoCliqueIn_extend_pivot hXwin_sub hX'v
                    (fun u hu => by
                      dsimp only [X_part] at hu
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
                      rw [hsame]
                      exact ⟨hu.1.2, hu.2⟩)
                    hcl_found
                  rw [hsub_eq] at hext
                  exact hext
                · have heq_rem : ell_next i_found = ell_rem i_found := by
                    dsimp only [ell_next]; simp [hsame]
                  rw [heq_rem] at hcl_found
                  rw [hasMonoCliqueIn_iff_colorGraph] at hcl_found ⊢
                  exact hasCliqueIn_mono hXwin_sub hcl_found
            | inr hRed =>
              -- Red pivot step:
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
              let ell_next : Fin r → Nat := fun i => if i = redCol then ell_rem i - 1 else ell_rem i
              have hP_same : prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell_next i) = P_nr := by
                dsimp only [P_nr]; apply prodFinRat_congr; intro i
                by_cases hi : i = redCol <;> simp [ell_next, hi]
              have hlam_target : c.lam ^ c.d1 * target =
                  C ^ c.d1 / ((c.lam ^ c.d1) ^ ell_next redCol *
                    prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell_next i)) := by
                dsimp only [target]
                rw [hP_same]
                have hred_next : ell_next redCol = ell_rem redCol - 1 := by dsimp only [ell_next]; simp
                rw [hred_next]
                have hpow := rat_pow_pred_mul (c.lam ^ c.d1) hred_pos
                rw [hpow]
                have hlam_ne : c.lam ^ c.d1 ≠ 0 := by
                  have := rat_pow_pos hlam0 c.d1
                  grind only
                have hassoc : ((c.lam ^ c.d1) ^ (ell_rem redCol - 1) * c.lam ^ c.d1) * P_nr =
                    c.lam ^ c.d1 * ((c.lam ^ c.d1) ^ (ell_rem redCol - 1) * P_nr) := by grind only
                rw [hassoc]
                exact rat_div_cancel_left_factor hlam_ne
              rw [hlam_target] at hRed
              have ih := multicolor_weighted_loop hr c col redCol hC_pos hh_pos hh_sum hW1_red fuel
                (by omega : maskCard X_R ≤ fuel) hdisj_R hYRY
                (by dsimp only [ell_next]; simp; omega) hRed
              cases ih with
              | inl hRedCl =>
                left
                rw [hasMonoCliqueIn_iff_colorGraph] at hRedCl ⊢
                have hsub_union : SubMask (fun u => X_R u || Y_R u) (fun u => X' u || Y' u) := by
                  intro u hu; simp only [Bool.or_eq_true] at hu ⊢
                  cases hu with
                  | inl h1 => exact Or.inl (hXR_sub u h1)
                  | inr h2 => exact Or.inr (hYR_sub u h2)
                have hv_union : (X' v || Y' v) = true := by simp [hX'v]
                have hext := hasCliqueIn_extend_pivot hsub_union hv_union
                  (fun u hu => by
                    simp only [Bool.or_eq_true] at hu
                    cases hu with
                    | inl h1 =>
                      dsimp only [X_R, redNbrMask] at h1; simp only [Bool.and_eq_true] at h1; exact h1.2
                    | inr h2 =>
                      dsimp only [Y_R, redPageMask] at h2; simp only [Bool.and_eq_true] at h2; exact h2.2)
                  hRedCl
                have hred_eq : ell_next redCol + 1 = ell_rem redCol := by
                  dsimp only [ell_next]; simp; omega
                rw [hred_eq] at hext
                exact hext
              | inr hNrCl =>
                obtain ⟨i_found, hi_ne, hcl_found⟩ := hNrCl
                right
                have heq_rem : ell_next i_found = ell_rem i_found := by
                  dsimp only [ell_next]; simp [hi_ne]
                rw [heq_rem] at hcl_found
                rw [hasMonoCliqueIn_iff_colorGraph] at hcl_found
                exact ⟨i_found, hi_ne, (hasMonoCliqueIn_iff_colorGraph col X' i_found _).mpr
                  (hasCliqueIn_mono hXR_sub hcl_found)⟩
          · -- Stopping case (`target < |Y'|^c.d1`): complete red `K_{ell_rem redCol}` inside `Y'`:
            left
            have hlt_Y : target < ((maskCard Y' : Nat) : Rat) ^ c.d1 := by grind only
            have htarget_ge : (C / c.lam ^ ell_rem redCol) ^ c.d1 ≤ target := by
              dsimp only [target]
              have hlam_ne : c.lam ^ ell_rem redCol ≠ 0 := by
                have := rat_pow_pos hlam0 (ell_rem redCol)
                grind only
              rw [rat_div_pow C (c.lam ^ ell_rem redCol) hlam_ne c.d1,
                  ← rat_pow_mul c.lam (ell_rem redCol) c.d1, Nat.mul_comm (ell_rem redCol) c.d1,
                  rat_pow_mul c.lam c.d1 (ell_rem redCol),
                  rat_le_div_iff (Rat.mul_pos hlam_pow_pos hP_pos)]
              have hcan : (C ^ c.d1 / (c.lam ^ c.d1) ^ ell_rem redCol) * (c.lam ^ c.d1) ^ ell_rem redCol =
                  C ^ c.d1 := rat_div_mul_cancel (by grind only)
              have hm := rat_mul_le_mul_left hP_le1
                (by have := rat_pow_pos hC_pos c.d1; grind only : 0 ≤ C ^ c.d1)
              have hassoc : (C ^ c.d1 / (c.lam ^ c.d1) ^ ell_rem redCol) *
                  ((c.lam ^ c.d1) ^ ell_rem redCol * P_nr) =
                  ((C ^ c.d1 / (c.lam ^ c.d1) ^ ell_rem redCol) * (c.lam ^ c.d1) ^ ell_rem redCol) * P_nr := by
                grind only
              rw [hassoc, hcan]; grind only
            have hpow_lt : (C / c.lam ^ ell_rem redCol) ^ c.d1 < ((maskCard Y' : Nat) : Rat) ^ c.d1 := by
              grind only
            have hbase_lt := rat_lt_of_pow_lt_pow
              (rat_div_nonneg (by grind only) (rat_pow_pos hlam0 (ell_rem redCol)))
              (by exact_mod_cast Nat.zero_le (maskCard Y'))
              hpow_lt
            have hCl_Y' := hW1_red (ell_rem redCol) Y' hred_pos hk_le hY'Y (by
              have := (rat_div_lt_iff (rat_pow_pos hlam0 (ell_rem redCol))).mp hbase_lt
              grind only)
            rw [hasMonoCliqueIn_iff_colorGraph] at hCl_Y' ⊢
            exact hasCliqueIn_mono (fun u hu => by simp [hu]) hCl_Y'

/-- **Theorem 6.1 (`theorem_6_1_multicolor_weighted_induction`, Kim–Liu Section 6.1):**
    For any certified `c : KappaCert`, there exist `0 < p' < c.p` and `D1_pow ≥ 3^(c.wn + c.wd)`
    such that for every `r ≥ 2`, `col : EdgeColoring r N`, designated `redCol : Fin r`,
    clique sizes `ell : Fin r → Nat` (`ell i ≥ 1`), non-red fractions `h : Fin r → Rat`
    (`h i > 0` for `i ≠ redCol`, `∑_{i ≠ redCol} h_i ≤ c.mu`), and `C ≥ 1` satisfying the
    page Ramsey bound, red density `≥ p'`, and size bound, `col` contains a monochromatic
    `K_{ell i}` in some color `i : Fin r`. -/
theorem theorem_6_1_multicolor_weighted_induction (c : KappaCert) :
    ∃ p' D1_pow : Rat,
      0 < p' ∧ p' < c.p ∧ (3 : Rat) ^ (c.wn + c.wd) ≤ D1_pow ∧
      ∀ {r N : Nat} (_ : 2 ≤ r) (col : EdgeColoring r N) (redCol : Fin r)
        (ell : Fin r → Nat) (h : Fin r → Rat) (C : Rat),
        (∀ i, 1 ≤ ell i) →
        (∀ i, i ≠ redCol → 0 < h i) →
        sumFinRat r (fun i => if i = redCol then 0 else h i) ≤ c.mu →
        1 ≤ C →
        (∀ (M_sub j : Nat), 1 ≤ j → j ≤ ell redCol →
          C ≤ (M_sub : Rat) * c.lam ^ j →
          ∀ col_sub : EdgeColoring r M_sub,
            ∃ i : Fin r, HasMonoClique col_sub i (if i = redCol then j else ell i)) →
        p' ≤ graphRedDensity (colorGraph col redCol) →
        D1_pow * C ^ c.wd ≤
          (N : Rat) ^ (c.wn + c.wd) * c.lam ^ (c.wd * ell redCol) *
            prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i) →
        ∃ i : Fin r, HasMonoClique col i (ell i) := by
  have hd1 : 2 ≤ c.d1 := kappaCert_d1_ge_two c
  have hd2 : 2 ≤ c.d2 := kappaCert_d2_ge_two c
  have hM_nat : 2 ≤ c.M := kappaCert_M_ge_two c
  have h2M_pos : (0 : Rat) < ((2 * c.M : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * c.M)
  let p' := c.p - 1 / ((2 * c.M : Nat) : Rat)
  let D_wd := ((2 * c.M : Nat) : Rat) ^ (c.wd * c.M)
  let D1_pow := (3 : Rat) ^ (c.wn + c.wd) * D_wd
  have hp'_diff : p' - c.p_star = 1 / ((2 * c.M : Nat) : Rat) := by
    dsimp only [p']; unfold KappaCert.p_star KappaCert.M
    have hcast : ((2 * (c.km * c.wn) : Nat) : Rat) = (2 : Rat) * ((c.km * c.wn : Nat) : Rat) := by
      exact_mod_cast rfl
    rw [hcast]
    have hM_nat' : 2 ≤ c.km * c.wn := hM_nat
    have hM_pos : (0 : Rat) < ((c.km * c.wn : Nat) : Rat) := by exact_mod_cast (by omega : 0 < c.km * c.wn)
    have hne : ((c.km * c.wn : Nat) : Rat) ≠ 0 := by grind only
    grind only
  have hp'_pos : 0 < p' := by
    have := c.p_star_pos
    have := rat_div_pos (by grind only : (0 : Rat) < 1) h2M_pos
    grind only
  have hp'_lt : p' < c.p := by
    dsimp only [p']
    have := rat_div_pos (by grind only : (0 : Rat) < 1) h2M_pos
    grind only
  have hD_ge1 : 1 ≤ D_wd := by
    dsimp only [D_wd]
    have h2M_ge1 : (1 : Rat) ≤ ((2 * c.M : Nat) : Rat) := by exact_mod_cast (by omega : 1 ≤ 2 * c.M)
    have hp := rat_pow_le_pow (by grind only) h2M_ge1 (c.wd * c.M)
    rw [rat_one_pow] at hp; exact hp
  have hD1_ge : (3 : Rat) ^ (c.wn + c.wd) ≤ D1_pow := by
    dsimp only [D1_pow]
    have hm := rat_mul_le_mul_left hD_ge1 (rat_pow_nonneg (by grind only : (0 : Rat) ≤ 3) (c.wn + c.wd))
    grind only
  -- Note `c.lam < 1` holds for every `c : KappaCert`:
  have hlam1 : c.lam < 1 := by
    have hgap := kappaCert_red_gap_pos c
    have hrl := c.lam_d1_le_rlam_d2
    have hmu0 : 0 < c.mu := c.h_param.2.2.1
    have hmu1 : c.mu < 1 := c.h_param.2.2.2.1
    have hp0 : 0 < c.p_star := c.p_star_pos
    have hp1 : c.p_star < 1 := c.p_star_lt_one
    have hrlam0 : 0 < c.r_lam := c.h_param.2.2.2.2.2
    have heps_pos : 0 < epsPiv := by unfold epsPiv; grind only
    have hrl_lt : c.r_lam ^ c.d2 < (c.r_lam + epsPiv) ^ c.d2 :=
      rat_pow_lt_pow (by grind only) (by grind only) (by omega : 1 ≤ c.d2)
    have hrhs_le1 : (1 - c.mu) ^ c.d2 * c.p_star ^ c.d1 ≤ 1 := by
      have h1 : (1 - c.mu) ^ c.d2 ≤ 1 := rat_pow_le_one (by grind only) (by grind only) c.d2
      have h2 : c.p_star ^ c.d1 ≤ 1 := rat_pow_le_one (by grind only) (by grind only) c.d1
      have hm := rat_mul_le_mul h1 h2 (rat_pow_nonneg (by grind only) c.d2) (by grind only)
      grind only
    have hlam_pow_lt1 : c.lam ^ c.d1 < 1 ^ c.d1 := by
      rw [rat_one_pow]; grind only
    exact rat_lt_of_pow_lt_pow (by have := c.h_param.2.2.2.2.1; grind only) (by grind only) hlam_pow_lt1
  refine ⟨p', D1_pow, hp'_pos, hp'_lt, hD1_ge, ?_⟩
  intro r N hr col redCol ell h C hell1 hh_pos hh_sum hC1 hPage hdens hsize
  have hlam0 : 0 < c.lam := c.h_param.2.2.2.2.1
  have hmu1 : c.mu < 1 := c.h_param.2.2.2.1
  -- Show `N ≥ 3` (in particular `2 ≤ N`):
  have hh_le1 : ∀ i : Fin r, i ≠ redCol → h i ≤ 1 := by
    intro i hi
    have hsingle : sumFinRat r (fun j => if j = i then h i else 0) ≤
        sumFinRat r (fun j => if j = redCol then 0 else h j) := by
      apply sumFinRat_le; intro j
      by_cases hj : j = i
      · subst hj; simp only [↓reduceIte, hi]; exact Rat.le_refl
      · simp only [hj, ↓reduceIte]
        by_cases hjr : j = redCol
        · simp only [hjr, ↓reduceIte]; exact Rat.le_refl
        · simp only [hjr, ↓reduceIte]; have := hh_pos j hjr; grind only
    rw [sumFinRat_single] at hsingle
    grind only
  have hP_wn_le1 : prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i) ≤ 1 := by
    apply prodFinRat_le_one
    · intro i; by_cases hi : i = redCol
      · simp only [hi, ↓reduceIte]; grind only
      · simp only [hi, ↓reduceIte]
        have := hh_pos i hi
        exact rat_pow_nonneg (rat_pow_nonneg (by grind only) c.wn) (ell i)
    · intro i; by_cases hi : i = redCol
      · simp only [hi, ↓reduceIte]; exact Rat.le_refl
      · simp only [hi, ↓reduceIte]
        have := hh_pos i hi
        exact rat_pow_le_one
          (rat_pow_nonneg (by grind only) c.wn)
          (rat_pow_le_one (by grind only) (hh_le1 i hi) c.wn)
          (ell i)
  have hfac_lt1 : c.lam ^ (c.wd * ell redCol) *
      prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i) < 1 := by
    have h1 : c.lam ^ (c.wd * ell redCol) < 1 := by
      have hp := rat_pow_lt_pow (by grind only) hlam1 (Nat.mul_le_mul c.h_nat.2.1 (hell1 redCol))
      rw [rat_one_pow] at hp; exact hp
    have hm := rat_mul_le_mul (by grind only : c.lam ^ (c.wd * ell redCol) ≤ c.lam ^ (c.wd * ell redCol))
      hP_wn_le1 (rat_pow_nonneg (by grind only) _) (by grind only)
    grind only
  have hCp_ge1 : 1 ≤ C ^ c.wd := by
    have hp := rat_pow_le_pow (by grind only) hC1 c.wd
    rw [rat_one_pow] at hp; exact hp
  have hD1C_ge : (3 : Rat) ^ (c.wn + c.wd) ≤ D1_pow * C ^ c.wd := by
    have hm := rat_mul_le_mul hD1_ge hCp_ge1
      (rat_pow_nonneg (by grind only : (0 : Rat) ≤ 3) _) (by grind only)
    grind only
  have hN_pow_gt : (3 : Rat) ^ (c.wn + c.wd) < (N : Rat) ^ (c.wn + c.wd) := by
    have hN_nn : (0 : Rat) ≤ (N : Rat) ^ (c.wn + c.wd) :=
      rat_pow_nonneg (by exact_mod_cast Nat.zero_le N) _
    have hN_pos : (0 : Rat) < (N : Rat) ^ (c.wn + c.wd) := by
      exact Classical.byContradiction fun hnot => by
        have hz : (N : Rat) ^ (c.wn + c.wd) = 0 := by grind only
        rw [hz] at hsize
        have := rat_pow_pos (by grind only : (0 : Rat) < 3) (c.wn + c.wd)
        grind only
    have hm := rat_mul_lt_mul_left hfac_lt1 hN_pos
    have hassoc : (N : Rat) ^ (c.wn + c.wd) *
        (c.lam ^ (c.wd * ell redCol) *
          prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i)) =
        (N : Rat) ^ (c.wn + c.wd) * c.lam ^ (c.wd * ell redCol) *
          prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i) := by grind only
    rw [hassoc] at hm
    grind only
  have hN_gt3 : (3 : Rat) < (N : Rat) :=
    rat_lt_of_pow_lt_pow (by grind only) (by exact_mod_cast Nat.zero_le N) hN_pow_gt
  have hN_ge2 : 2 ≤ N := by
    have hnat : 3 < N := by exact_mod_cast hN_gt3
    omega
  let G := colorGraph col redCol
  obtain ⟨X, Y, hdisj, _, hX1, hY1, h3X, h3Y, hbip⟩ := lemma_4_2_balanced_cut hN_ge2 G hdens
  by_cases hNrY : ∃ i : Fin r, i ≠ redCol ∧ HasMonoCliqueIn col Y i (ell i)
  · obtain ⟨i0, _, hclY⟩ := hNrY
    refine ⟨i0, ?_⟩
    rw [HasMonoClique, hasMonoCliqueIn_iff_colorGraph]
    exact hasClique_of_hasCliqueIn ((hasMonoCliqueIn_iff_colorGraph col Y i0 _).mp hclY)
  · -- No non-red `K_{ell i}` inside `Y`, so `hPage` always yields a red `K_j` in `Y' ⊆ Y`:
    have hW1_red : ∀ (j : Nat) (Y' : Fin N → Bool), 1 ≤ j → j ≤ ell redCol → SubMask Y' Y →
        C ≤ ((maskCard Y' : Nat) : Rat) * c.lam ^ j → HasMonoCliqueIn col Y' redCol j := by
      intro j Y' hj1 hj2 hY'Y hcard
      obtain ⟨i_win, hcl_sub⟩ := hPage (maskCard Y') j hj1 hj2 hcard (inducedColoring col Y')
      have hcl_in := hasMonoCliqueIn_of_induced col Y' i_win hcl_sub
      by_cases hi : i_win = redCol
      · subst hi; simp only [↓reduceIte] at hcl_in; exact hcl_in
      · exfalso
        simp only [hi, ↓reduceIte] at hcl_in
        apply hNrY
        refine ⟨i_win, hi, ?_⟩
        rw [hasMonoCliqueIn_iff_colorGraph] at hcl_in ⊢
        exact hasCliqueIn_mono hY'Y hcl_in
    -- Establish initial potential via `uniform_potential_lower`:
    have hdens_pstar : c.p_star ≤ bipRedDensity G X Y := by
      have := rat_div_pos (by grind only : (0 : Rat) < 1) h2M_pos
      grind only
    have hunif := uniform_potential_lower G (d1 := c.d1) (d2 := c.d2)
      (by omega) (by omega) hX1 hY1 hdens_pstar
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
    have hsize_XY : D_wd * C ^ c.wd ≤
        ((maskCard X : Nat) : Rat) ^ c.wn * ((maskCard Y : Nat) : Rat) ^ c.wd *
          c.lam ^ (c.wd * ell redCol) *
          prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i) := by
      have h3p_pos : (0 : Rat) < (3 : Rat) ^ (c.wn + c.wd) := rat_pow_pos (by grind only) _
      apply rat_le_of_mul_le_mul_left h3p_pos
      have hlhs : (3 : Rat) ^ (c.wn + c.wd) * (D_wd * C ^ c.wd) = D1_pow * C ^ c.wd := by
        dsimp only [D1_pow]; grind only
      rw [hlhs]
      have hP_pos : 0 < prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i) := by
        apply prodFinRat_pos; intro i
        by_cases hi : i = redCol
        · simp only [hi, ↓reduceIte]; grind only
        · simp only [hi, ↓reduceIte]
          exact rat_pow_pos (rat_pow_pos (hh_pos i hi) c.wn) (ell i)
      have hfac_pos : 0 < c.lam ^ (c.wd * ell redCol) *
          prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i) :=
        Rat.mul_pos (rat_pow_pos hlam0 _) hP_pos
      have hm := rat_mul_le_mul_right hN_split (by grind only : 0 ≤ c.lam ^ (c.wd * ell redCol) *
        prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i))
      have h1 : (N : Rat) ^ (c.wn + c.wd) *
          (c.lam ^ (c.wd * ell redCol) *
            prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i)) =
          (N : Rat) ^ (c.wn + c.wd) * c.lam ^ (c.wd * ell redCol) *
            prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i) := by grind only
      have h2 : ((3 : Rat) ^ (c.wn + c.wd) *
          (((maskCard X : Nat) : Rat) ^ c.wn * ((maskCard Y : Nat) : Rat) ^ c.wd)) *
          (c.lam ^ (c.wd * ell redCol) *
            prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i)) =
          (3 : Rat) ^ (c.wn + c.wd) *
            (((maskCard X : Nat) : Rat) ^ c.wn * ((maskCard Y : Nat) : Rat) ^ c.wd *
              c.lam ^ (c.wd * ell redCol) *
              prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i)) := by grind only
      rw [h1, h2] at hm
      exact Rat.le_trans hsize hm
    -- Raise `hsize_XY` to `c.km`:
    have hlhs_nn : 0 ≤ D_wd * C ^ c.wd :=
      Rat.mul_nonneg (by grind only) (rat_pow_nonneg (by grind only) c.wd)
    have hsize_km := rat_pow_le_pow hlhs_nn hsize_XY c.km
    have hD_km : D_wd ^ c.km = ((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2) := by
      dsimp only [D_wd]; rw [← rat_pow_mul]
      have hexp : c.wd * c.M * c.km = c.d1 * c.d2 := by
        unfold KappaCert.d1 KappaCert.d2 KappaCert.M; ac_rfl
      rw [hexp]
    have hC_km : (C ^ c.wd) ^ c.km = C ^ c.d1 := by
      rw [← rat_pow_mul, Nat.mul_comm c.wd c.km]; rfl
    have hX_km : (((maskCard X : Nat) : Rat) ^ c.wn) ^ c.km = ((maskCard X : Nat) : Rat) ^ c.d2 := by
      rw [← rat_pow_mul, Nat.mul_comm c.wn c.km]; rfl
    have hY_km : (((maskCard Y : Nat) : Rat) ^ c.wd) ^ c.km = ((maskCard Y : Nat) : Rat) ^ c.d1 := by
      rw [← rat_pow_mul, Nat.mul_comm c.wd c.km]; rfl
    have hlam_km : (c.lam ^ (c.wd * ell redCol)) ^ c.km = (c.lam ^ c.d1) ^ ell redCol := by
      rw [← rat_pow_mul, ← rat_pow_mul]
      have hexp : c.wd * ell redCol * c.km = c.d1 * ell redCol := by unfold KappaCert.d1; ac_rfl
      rw [hexp]
    have hP_km : (prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.wn) ^ ell i)) ^ c.km =
        prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell i) := by
      rw [prodFinRat_pow]
      apply prodFinRat_congr; intro i
      by_cases hi : i = redCol
      · simp [hi, rat_one_pow]
      · simp only [hi, ↓reduceIte]
        rw [← rat_pow_mul (h i) c.wn (ell i), ← rat_pow_mul (h i) (c.wn * ell i) c.km,
            ← rat_pow_mul (h i) c.d2 (ell i)]
        have hexp : c.wn * ell i * c.km = c.d2 * ell i := by unfold KappaCert.d2; ac_rfl
        rw [hexp]
    rw [rat_mul_pow, rat_mul_pow, rat_mul_pow, rat_mul_pow,
        hD_km, hC_km, hX_km, hY_km, hlam_km, hP_km] at hsize_km
    let P_d2 := prodFinRat r (fun i => if i = redCol then 1 else (h i ^ c.d2) ^ ell i)
    have hPd2_pos : 0 < P_d2 := by
      dsimp only [P_d2]; apply prodFinRat_pos; intro i
      by_cases hi : i = redCol
      · simp only [hi, ↓reduceIte]; grind only
      · simp only [hi, ↓reduceIte]
        exact rat_pow_pos (rat_pow_pos (hh_pos i hi) c.d2) (ell i)
    have hden_pos : 0 < (c.lam ^ c.d1) ^ ell redCol * P_d2 :=
      Rat.mul_pos (rat_pow_pos (rat_pow_pos hlam0 c.d1) _) hPd2_pos
    have hD_pos : 0 < ((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2) := rat_pow_pos h2M_pos (c.d1 * c.d2)
    have htarget_le_unif :
        C ^ c.d1 / ((c.lam ^ c.d1) ^ ell redCol * P_d2) ≤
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
          ((c.lam ^ c.d1) ^ ell redCol * P_d2) :=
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
            ((c.lam ^ c.d1) ^ ell redCol * P_d2)) =
          ((2 * c.M : Nat) : Rat) ^ (c.d1 * c.d2) *
          (((bipRedDensity G X Y - c.p_star) ^ (c.d1 * c.d2) *
            ((maskCard X : Nat) : Rat) ^ c.d2 * ((maskCard Y : Nat) : Rat) ^ c.d1) *
            ((c.lam ^ c.d1) ^ ell redCol * P_d2)) := by grind only
      have hlhs_assoc : 1 * (((maskCard X : Nat) : Rat) ^ c.d2 * ((maskCard Y : Nat) : Rat) ^ c.d1 *
          ((c.lam ^ c.d1) ^ ell redCol * P_d2)) =
          ((maskCard X : Nat) : Rat) ^ c.d2 * ((maskCard Y : Nat) : Rat) ^ c.d1 *
            (c.lam ^ c.d1) ^ ell redCol * P_d2 := by
        dsimp only [P_d2]; grind only
      rw [hrhs_assoc, hlhs_assoc] at hm2
      exact Rat.le_trans hsize_km hm2
    have hpot_init := hasPotentialAtLeast_mono htarget_le_unif hunif
    cases multicolor_weighted_loop hr c col redCol (by grind only : 0 < C)
        hh_pos hh_sum hW1_red (maskCard X) (Nat.le_refl _) hdisj (fun _ h => h) (Nat.le_refl _) hpot_init with
    | inl hRedCl =>
      refine ⟨redCol, ?_⟩
      rw [HasMonoClique, hasMonoCliqueIn_iff_colorGraph]
      exact hasClique_of_hasCliqueIn ((hasMonoCliqueIn_iff_colorGraph col _ redCol _).mp hRedCl)
    | inr hNrCl =>
      obtain ⟨i0, _, hclX⟩ := hNrCl
      refine ⟨i0, ?_⟩
      rw [HasMonoClique, hasMonoCliqueIn_iff_colorGraph]
      exact hasClique_of_hasCliqueIn ((hasMonoCliqueIn_iff_colorGraph col _ i0 _).mp hclX)

/-! ## Section 3: Definition 6.2 (`LevelAdmissible`), Level $0$, and Theorem 6.3 (`theorem_6_3_level_step`) -/

def levelTarget (r s : Nat) (a : Fin (r - s) → Nat) (k : Nat) (i : Fin r) : Nat :=
  if h : i.val < r - s then a ⟨i.val, h⟩ else k

/-- **Definition 6.2 (`LevelAdmissible`, Kim–Liu Section 6.2):**
    For $0 \le s \le r$, $0 \le S \le 1$, and $B \ge 1$, $(S, B)$ is $s$-admissible if there exists
    $C \ge 1$ such that $R(a_1, \dots, a_{r - s}, k, \dots, k) \le C B^k \prod_{i=1}^{r - s} L_i^{-a_i}$
    for all $k, a_i \ge 1$ and $L_i > 0$ with $\sum_i L_i \le S$. -/
def LevelAdmissible (r s : Nat) (S B : Rat) : Prop :=
  s ≤ r ∧ 0 ≤ S ∧ S ≤ 1 ∧ 1 ≤ B ∧
  ∃ C : Rat, 1 ≤ C ∧
    ∀ (N k : Nat) (a : Fin (r - s) → Nat) (L : Fin (r - s) → Rat),
      1 ≤ k →
      (∀ i, 1 ≤ a i) →
      (∀ i, 0 < L i) →
      sumFinRat (r - s) L ≤ S →
      C * B ^ k ≤ (N : Rat) * prodFinRat (r - s) (fun i => L i ^ a i) →
      ∀ col : EdgeColoring r N, ∃ i : Fin r, HasMonoClique col i (levelTarget r s a k i)

theorem levelAdmissible_mono {r s : Nat} {S B T B' : Rat}
    (h : LevelAdmissible r s S B) (hT0 : 0 ≤ T) (hTS : T ≤ S) (hBB' : B ≤ B') :
    LevelAdmissible r s T B' := by
  obtain ⟨hsr, _, hS1, hB1, C, hC1, hRam⟩ := h
  refine ⟨hsr, hT0, Rat.le_trans hTS hS1, Rat.le_trans hB1 hBB', C, hC1, ?_⟩
  intro N k a L hk ha hL_pos hL_sum hN col
  have hBk : B ^ k ≤ B' ^ k := rat_pow_le_pow (by grind only) hBB' k
  have hCB : C * B ^ k ≤ C * B' ^ k := rat_mul_le_mul_left hBk (by grind only : 0 ≤ C)
  exact hRam N k a L hk ha hL_pos (Rat.le_trans hL_sum hTS) (Rat.le_trans hCB hN) col

/-- **$0$-Admissibility of $(1, 1)$ (`zero_admissible_one_one`, Kim–Liu Section 6.2):**
    Follows immediately from `erdos_szekeres_multicolor` (Equation (16)). -/
theorem zero_admissible_one_one {r : Nat} (hr : 2 ≤ r) :
    LevelAdmissible r 0 1 1 := by
  refine ⟨Nat.zero_le r, by grind only, Rat.le_refl, Rat.le_refl, 1, Rat.le_refl, ?_⟩
  intro N _k a L _hk ha hL_pos hL_sum hN col
  rw [rat_one_pow, Rat.mul_one] at hN
  let a_r : Fin r → Nat := a
  let L_r : Fin r → Rat := L
  have hL_le1 : ∀ i : Fin r, L_r i ≤ 1 := by
    intro i
    have hs : sumFinRat r (fun j => if j = i then L_r i else 0) ≤ sumFinRat r L_r := by
      apply sumFinRat_le; intro j
      by_cases hj : j = i
      · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
      · simp only [hj, ↓reduceIte]; have := hL_pos j; grind only
    rw [sumFinRat_single] at hs
    exact Rat.le_trans hs hL_sum
  have hprod_le : prodFinRat r (fun i => L_r i ^ a_r i) ≤
      prodFinRat r (fun i => L_r i ^ (a_r i - 1)) := by
    apply prodFinRat_le
    · intro i; have := hL_pos i; exact rat_pow_nonneg (by grind only) _
    · intro i; have := hL_pos i
      exact rat_pow_anti_exp (by grind only) (hL_le1 i) (by omega : a_r i - 1 ≤ a_r i)
  have hN_es : 1 ≤ (N : Rat) * prodFinRat r (fun i => L_r i ^ (a_r i - 1)) := by
    have hm := rat_mul_le_mul_left hprod_le (by exact_mod_cast Nat.zero_le N : (0 : Rat) ≤ (N : Rat))
    exact Rat.le_trans hN hm
  obtain ⟨i_win, hcl⟩ := erdos_szekeres_multicolor hr a_r ha L_r hL_pos hL_sum hN_es col
  refine ⟨i_win, ?_⟩
  have htgt : levelTarget r 0 a _k i_win = a_r i_win := by
    unfold levelTarget; simp [i_win.isLt]; rfl
  rw [htgt]; exact hcl

/-- Diagonal extraction at level `s = r`: if `LevelAdmissible r r 0 B_raw` and `B_raw < num / den`,
    then `R_r(k) ≤ (num / den)^k` for all `k ≥ K₀`. -/
theorem diagonal_multicolor_of_level_r {r : Nat} {B_raw : Rat} {num den : Nat}
    (hden : 1 ≤ den)
    (hlvl : LevelAdmissible r r 0 B_raw)
    (hlt : B_raw < (num : Rat) / (den : Rat)) :
    ∃ K₀ : Nat, 1 ≤ K₀ ∧
      ∀ (k N : Nat), K₀ ≤ k →
        den ^ k * N ≥ num ^ k →
        ∀ col : EdgeColoring r N, ∃ i : Fin r, HasMonoClique col i k := by
  obtain ⟨_, _, _, hB1, C, hC1, hRam⟩ := hlvl
  have hBraw_pos : 0 < B_raw := by grind only
  have hden_pos : (0 : Rat) < (den : Rat) := by exact_mod_cast (by omega : 0 < den)
  obtain ⟨K₀, hK0, habsorb⟩ := absorb_const_base hC1 hBraw_pos hlt
  refine ⟨K₀, hK0, ?_⟩
  intro k N hk hN_nat col
  have hk1 : 1 ≤ k := by omega
  have hN_rat_mul : ((num : Rat) ^ k) ≤ ((den : Rat) ^ k) * (N : Rat) := by
    have hcast : ((num ^ k : Nat) : Rat) ≤ ((den ^ k * N : Nat) : Rat) := by exact_mod_cast hN_nat
    have h1 : ((num ^ k : Nat) : Rat) = (num : Rat) ^ k := by exact_mod_cast rfl
    have h2 : ((den ^ k * N : Nat) : Rat) = (den : Rat) ^ k * (N : Rat) := by exact_mod_cast rfl
    rw [h1, h2] at hcast; exact hcast
  have hBtgt_le_N : ((num : Rat) / (den : Rat)) ^ k ≤ (N : Rat) := by
    rw [rat_div_pow (num : Rat) (den : Rat) (by grind only) k,
        rat_div_le_iff (rat_pow_pos hden_pos k)]
    grind only
  have hCB_le_N : C * B_raw ^ k ≤ (N : Rat) := Rat.le_trans (habsorb k hk) hBtgt_le_N
  have hsub_z : r - r = 0 := Nat.sub_self r
  let a0 : Fin (r - r) → Nat := fun i => by rw [hsub_z] at i; exact Fin.elim0 i
  let L0 : Fin (r - r) → Rat := fun i => by rw [hsub_z] at i; exact Fin.elim0 i
  have ha0 : ∀ i, 1 ≤ a0 i := fun i => by
    have : i.val < 0 := by have := i.isLt; omega
    omega
  have hL0_pos : ∀ i, 0 < L0 i := fun i => by
    have : i.val < 0 := by have := i.isLt; omega
    omega
  have hsum0 : sumFinRat (r - r) L0 ≤ 0 := by
    have h0 : ∀ (n : Nat), n = 0 → ∀ (f : Fin n → Rat), sumFinRat n f = 0 := by
      intro n hn; subst hn; intro _; rfl
    rw [h0 (r - r) hsub_z L0]; exact Rat.le_refl
  have hprod0 : prodFinRat (r - r) (fun i => L0 i ^ a0 i) = 1 := by
    have h0 : ∀ (n : Nat), n = 0 → ∀ (f : Fin n → Rat), prodFinRat n f = 1 := by
      intro n hn; subst hn; intro _; rfl
    exact h0 (r - r) hsub_z _
  rw [← Rat.mul_one (N : Rat), ← hprod0] at hCB_le_N
  obtain ⟨i_win, hcl⟩ := hRam N k a0 L0 hk1 ha0 hL0_pos hsum0 hCB_le_N col
  refine ⟨i_win, ?_⟩
  have htgt : levelTarget r r a0 k i_win = k := by
    unfold levelTarget
    have hnot : ¬ (i_win.val < r - r) := by omega
    exact dite_false_eq hnot
  rw [htgt] at hcl
  exact hcl

/-- Pure-scalar rational factor lemma for `c_free` and `h_free` in Theorem 6.3:
    if `T ^ (wn + wd) ≤ dS ^ wd * dM ^ wn`, `c_i = (dS * L_i) / T`, and `h_i = (dM * L_i) / T`,
    then `L_i ^ (wn + wd) ≤ c_i ^ wd * h_i ^ wn`. -/
theorem level_free_coeff_pow_ge {T dS dM Li : Rat} {wn wd : Nat}
    (hT : 0 < T) (_hdS : 0 < dS) (_hdM : 0 < dM) (hLi : 0 < Li)
    (hTU : T ^ (wn + wd) ≤ dS ^ wd * dM ^ wn) :
    Li ^ (wn + wd) ≤ ((dS * Li) / T) ^ wd * ((dM * Li) / T) ^ wn := by
  have hT_ne : T ≠ 0 := by grind only
  rw [rat_div_pow (dS * Li) T hT_ne wd,
      rat_div_pow (dM * Li) T hT_ne wn,
      rat_mul_pow dS Li wd,
      rat_mul_pow dM Li wn]
  have hTp_wd : 0 < T ^ wd := rat_pow_pos hT wd
  have hTp_wn : 0 < T ^ wn := rat_pow_pos hT wn
  have hTp_sum : T ^ (wn + wd) = T ^ wd * T ^ wn := by
    rw [Nat.add_comm wn wd, rat_pow_add]
  apply rat_le_of_mul_le_mul_right (Rat.mul_pos hTp_wd hTp_wn)
  have hTp_wd_ne : T ^ wd ≠ 0 := by grind only
  have hTp_wn_ne : T ^ wn ≠ 0 := by grind only
  have hrhs : (((dS ^ wd * Li ^ wd) / T ^ wd) * ((dM ^ wn * Li ^ wn) / T ^ wn)) *
      (T ^ wd * T ^ wn) = (dS ^ wd * dM ^ wn) * (Li ^ (wn + wd)) := by
    have hLi_sum : Li ^ (wn + wd) = Li ^ wd * Li ^ wn := by
      rw [Nat.add_comm wn wd, rat_pow_add]
    rw [hLi_sum]; grind only
  rw [hrhs, ← hTp_sum]
  have hLip_nn : 0 ≤ Li ^ (wn + wd) := rat_pow_nonneg (by grind only) _
  have hm := rat_mul_le_mul_left hTU hLip_nn
  grind only

/-- Density lower bound for the densest color in `I = {m, ..., r - 1}` when every vertex has
    fewer than `L_i * N` neighbors in each free color `i < m` (`m + s = r`, `1 ≤ s`, `2 ≤ N`). -/
theorem exists_dense_color_in_I {r N m s : Nat} (hms : m + s = r) (hs : 1 ≤ s) (hN : 2 ≤ N)
    (col : EdgeColoring r N)
    {L : Fin m → Rat} {T p p' : Rat}
    (_hT0 : 0 ≤ T) (hTp : T ≤ 1 - (s : Rat) * p) (hp0 : 0 < p)
    (hL_sum : sumFinRat m L ≤ T)
    (hN_thresh : 1 + 1 / (p - p') ≤ (N : Rat)) (hpp' : p' < p)
    (hno_deg : ∀ (i : Fin m) (v : Fin N),
      ((maskCard (fun u => (colorGraph col ⟨i.val, by omega⟩).adj v u) : Nat) : Rat) <
        L i * (N : Rat)) :
    ∃ redCol : Fin r, m ≤ redCol.val ∧ p' ≤ graphRedDensity (colorGraph col redCol) := by
  have hNm1_pos : (0 : Rat) < (N : Rat) - 1 := by
    have hN2_rat : (2 : Rat) ≤ (N : Rat) := by exact_mod_cast hN
    grind only
  have hNm1_cast : (((N - 1 : Nat) : Rat)) = (N : Rat) - 1 := by
    have hnat : (N - 1) + 1 = N := by omega
    have hrat : (((N - 1 : Nat) : Rat)) + 1 = (N : Rat) := by exact_mod_cast hnat
    grind only
  have hN_pos : (0 : Rat) < (N : Rat) := by grind only
  have hden_cast : ((N * (N - 1) : Nat) : Rat) = (N : Rat) * ((N : Rat) - 1) := by
    have hc : ((N * (N - 1) : Nat) : Rat) = (N : Rat) * (((N - 1 : Nat) : Rat)) := by exact_mod_cast rfl
    rw [hc, hNm1_cast]
  -- Bound each free color's density by `L_i * (N / (N - 1))`:
  have hfree_dens : ∀ i : Fin m,
      graphRedDensity (colorGraph col ⟨i.val, by omega⟩) ≤ L i * ((N : Rat) / ((N : Rat) - 1)) := by
    intro i
    unfold graphRedDensity
    rw [hden_cast, rat_div_le_iff (Rat.mul_pos hN_pos hNm1_pos)]
    have hsum_v : ((orderedRedEdges (colorGraph col ⟨i.val, by omega⟩) : Nat) : Rat) =
        sumFinRat N (fun v => ((maskCard (fun u => (colorGraph col ⟨i.val, by omega⟩).adj v u) : Nat) : Rat)) := by
      unfold orderedRedEdges maskCard
      rw [sumFinNat_toRat]
    rw [hsum_v]
    have hle_sum : sumFinRat N (fun v =>
        ((maskCard (fun u => (colorGraph col ⟨i.val, by omega⟩).adj v u) : Nat) : Rat)) ≤
        sumFinRat N (fun _ => L i * (N : Rat)) :=
      sumFinRat_le (fun v => by have := hno_deg i v; grind only)
    rw [sumFinRat_const] at hle_sum
    have hNm1_ne : (N : Rat) - 1 ≠ 0 := by grind only
    have hrhs_eq : (L i * ((N : Rat) / ((N : Rat) - 1))) * ((N : Rat) * ((N : Rat) - 1)) =
        (N : Rat) * (L i * (N : Rat)) := by
      have hcan := rat_div_mul_cancel (a := (N : Rat)) hNm1_ne
      grind only
    rw [hrhs_eq]; exact hle_sum
  have hratio_nn : 0 ≤ (N : Rat) / ((N : Rat) - 1) := rat_div_nonneg (by grind only) hNm1_pos
  have hfree_sum : sumFinRat m (fun i => graphRedDensity (colorGraph col ⟨i.val, by omega⟩)) ≤
      T * ((N : Rat) / ((N : Rat) - 1)) := by
    have h1 := sumFinRat_le hfree_dens
    rw [sumFinRat_mul_right] at h1
    exact Rat.le_trans h1 (rat_mul_le_mul_right hL_sum hratio_nn)
  -- Sum over all `r` colors is `1`:
  have htot := sum_graphRedDensity_colors hN col
  rw [sumFinRat_split_at m s hms] at htot
  have hs_ge1 : (1 : Rat) ≤ (s : Rat) := by exact_mod_cast hs
  have hT_le1 : T ≤ 1 := by
    have hsp_pos : 0 < (s : Rat) * p := Rat.mul_pos (by grind only) hp0
    grind only
  -- Algebraic identity `1 - T * (N / (N - 1)) = (1 - T) - T / (N - 1)`:
  have hrem_id : 1 - T * ((N : Rat) / ((N : Rat) - 1)) = (1 - T) - T / ((N : Rat) - 1) := by
    have hNm1_ne : (N : Rat) - 1 ≠ 0 := by grind only
    have h1 : (N : Rat) / ((N : Rat) - 1) = 1 + 1 / ((N : Rat) - 1) := by grind only
    rw [h1]; grind only
  have hT_div_le : T / ((N : Rat) - 1) ≤ (s : Rat) * (1 / ((N : Rat) - 1)) := by
    have h1 : T / ((N : Rat) - 1) ≤ 1 / ((N : Rat) - 1) := rat_div_le_div_right hT_le1 hNm1_pos
    have h2 : 1 * (1 / ((N : Rat) - 1)) ≤ (s : Rat) * (1 / ((N : Rat) - 1)) :=
      rat_mul_le_mul_right hs_ge1 (rat_div_nonneg (by grind only) hNm1_pos)
    grind only
  have h1_div_le_gap : 1 / ((N : Rat) - 1) ≤ p - p' := by
    have hgap_pos : 0 < p - p' := by grind only
    rw [rat_div_le_iff hNm1_pos]
    have h1 : 1 ≤ ((N : Rat) - 1) * (p - p') := by
      have hm := (rat_div_le_iff hgap_pos).mp (by grind only : 1 / (p - p') ≤ (N : Rat) - 1)
      grind only
    grind only
  have hI_sum_ge : (s : Rat) * p' ≤
      sumFinRat s (fun j => graphRedDensity (colorGraph col ⟨m + j.val, by omega⟩)) := by
    have hm_sp' : (s : Rat) * p' ≤ (s : Rat) * (p - 1 / ((N : Rat) - 1)) :=
      rat_mul_le_mul_left (by grind only) (by grind only : 0 ≤ (s : Rat))
    grind only
  -- Pigeonhole over `j : Fin s`:
  exact Classical.byContradiction fun hnone => by
    have hall_lt : ∀ j : Fin s,
        0 < p' - graphRedDensity (colorGraph col ⟨m + j.val, by omega⟩) := by
      intro j
      exact Classical.byContradiction fun hge =>
        hnone ⟨⟨m + j.val, by omega⟩, by dsimp only; omega, by grind only⟩
    let j0 : Fin s := ⟨0, by omega⟩
    have hpos_diff : 0 < sumFinRat s (fun j =>
        p' - graphRedDensity (colorGraph col ⟨m + j.val, by omega⟩)) := by
      have hsingle : sumFinRat s (fun j =>
          if j = j0 then p' - graphRedDensity (colorGraph col ⟨m + j0.val, by omega⟩) else 0) ≤
          sumFinRat s (fun j => p' - graphRedDensity (colorGraph col ⟨m + j.val, by omega⟩)) := by
        apply sumFinRat_le; intro j
        by_cases hj : j = j0
        · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
        · simp only [hj, ↓reduceIte]; have := hall_lt j; grind only
      rw [sumFinRat_single] at hsingle
      have := hall_lt j0
      grind only
    rw [sumFinRat_sub, sumFinRat_const] at hpos_diff
    grind only

theorem rat_le_pow_of_ge_one {x : Rat} (hx : 1 ≤ x) : ∀ {d : Nat}, 1 ≤ d → x ≤ x ^ d
  | 0, hd => by omega
  | 1, _ => by rw [rat_pow_one_eq]; exact Rat.le_refl
  | d' + 2, _ => by
    have ih := rat_le_pow_of_ge_one hx (by omega : 1 ≤ d' + 1)
    have h1 : x ^ (d' + 1) * 1 ≤ x ^ (d' + 1) * x :=
      rat_mul_le_mul_left hx (rat_pow_nonneg (by grind only) (d' + 1))
    rw [Rat.pow_succ x (d' + 1)]
    grind only

theorem rat_mul_div_assoc (a b c : Rat) : (a * b) / c = (a / c) * b := by grind only

theorem rat_div_one_eq (a : Rat) : a / (1 : Rat) = a := by grind only

theorem rat_le_of_lt {a b : Rat} (h : a < b) : a ≤ b := by grind only

theorem rat_ne_zero_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := by grind only

theorem rat_nonneg_of_ge_one {a : Rat} (h : 1 ≤ a) : 0 ≤ a := by grind only

theorem rat_pos_of_gt_one {a : Rat} (h : 1 < a) : 0 < a := by grind only

private theorem pow_comm_swap (B : Rat) (a b : Nat) : (B ^ a) ^ b = (B ^ b) ^ a :=
  (rat_pow_mul B a b).symm.trans
    ((congrArg (fun n => B ^ n) (Nat.mul_comm a b)).trans (rat_pow_mul B b a))

private theorem size_rhs_pow_k (B' lam h : Rat) (wn wd k sm1 : Nat) :
    (B' ^ (wn + wd) * (lam ^ wd * (h ^ wn) ^ sm1)) ^ k =
      (B' ^ k) ^ (wn + wd) * (lam ^ (wd * k) * ((h ^ wn) ^ k) ^ sm1) := by
  rw [rat_mul_pow, rat_mul_pow]
  rw [pow_comm_swap B' (wn + wd) k]
  rw [← rat_pow_mul lam wd k]
  rw [pow_comm_swap (h ^ wn) sm1 k]

private theorem size_c1_pow_step {wsum k : Nat} {DC0 C1 B' N_rat : Rat}
    (hC1_nn : 0 ≤ C1) (hB'_nn : 0 ≤ B')
    (hDC0_pow : DC0 ≤ C1 ^ wsum) (hN : C1 * B' ^ k ≤ N_rat) :
    DC0 * (B' ^ k) ^ wsum ≤ N_rat ^ wsum := by
  have h1 : DC0 * (B' ^ k) ^ wsum ≤ C1 ^ wsum * (B' ^ k) ^ wsum :=
    rat_mul_le_mul_right hDC0_pow (rat_pow_nonneg (rat_pow_nonneg hB'_nn k) wsum)
  rw [← rat_mul_pow C1 (B' ^ k) wsum] at h1
  have h2 : (C1 * B' ^ k) ^ wsum ≤ N_rat ^ wsum :=
    rat_pow_le_pow (Rat.mul_nonneg hC1_nn (rat_pow_nonneg hB'_nn k)) hN wsum
  exact Rat.le_trans h1 h2

private theorem size_algebra_zero_m {A B X Y Z N_w : Rat}
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h1 : B ≤ X * (Y * Z)) (h2 : A * X ≤ N_w) :
    A * B ≤ N_w * Y * Z := by
  have m1 : A * B ≤ A * (X * (Y * Z)) := rat_mul_le_mul_left h1 hA
  have m2 : (A * X) * (Y * Z) ≤ N_w * (Y * Z) := rat_mul_le_mul_right h2 (Rat.mul_nonneg hY hZ)
  grind only

private theorem size_algebra_pos_m {D1 C0w Bkw Pcw Nw PLw Ph Y Z : Rat}
    (hPcw : 0 < Pcw) (hNw : 0 ≤ Nw) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hcore : (D1 * C0w) * Bkw ≤ (Nw * PLw) * Y * Z)
    (hsplit : PLw ≤ Pcw * Ph) :
    D1 * ((C0w * Bkw) / Pcw) ≤ Nw * Y * (Ph * Z) := by
  apply rat_le_of_mul_le_mul_right hPcw
  have hne : Pcw ≠ 0 := by grind only
  have e1 : (D1 * ((C0w * Bkw) / Pcw)) * Pcw = (D1 * C0w) * Bkw := by
    have hcan : ((C0w * Bkw) / Pcw) * Pcw = C0w * Bkw := rat_div_mul_cancel hne
    grind only
  have hm1 : Nw * PLw ≤ Nw * (Pcw * Ph) := rat_mul_le_mul_left hsplit hNw
  have hm2 : (Nw * PLw) * (Y * Z) ≤ (Nw * (Pcw * Ph)) * (Y * Z) :=
    rat_mul_le_mul_right hm1 (Rat.mul_nonneg hY hZ)
  have e2 : (Nw * PLw) * (Y * Z) = (Nw * PLw) * Y * Z := by grind only
  have e3 : (Nw * (Pcw * Ph)) * (Y * Z) = (Nw * Y * (Ph * Z)) * Pcw := by grind only
  rw [e2, e3] at hm2
  rw [e1]
  exact Rat.le_trans hcore hm2

/-- Pure-scalar rational size inequality for Theorem 6.3 (`m = 0` case and core of `m ≥ 1` case). -/
theorem theorem_6_3_size_ineq_zero_m
    {wn wd k sm1 : Nat} {DC0 C1 B B' N_rat lam h : Rat}
    (hwn : 1 ≤ wn) (_hwd : 1 ≤ wd)
    (hDC0_1 : 1 ≤ DC0) (hDC0_C1 : DC0 ≤ C1)
    (hB0 : 0 ≤ B) (hB'0 : 0 < B') (hlam0 : 0 ≤ lam) (hh0 : 0 ≤ h)
    (hN : C1 * B' ^ k ≤ N_rat)
    (hBB' : B ^ wd ≤ B' ^ (wn + wd) * (lam ^ wd * (h ^ wn) ^ sm1)) :
    DC0 * (B ^ k) ^ wd ≤ N_rat ^ (wn + wd) * lam ^ (wd * k) * ((h ^ wn) ^ k) ^ sm1 := by
  have hBB'_k : (B ^ k) ^ wd ≤
      (B' ^ k) ^ (wn + wd) * (lam ^ (wd * k) * ((h ^ wn) ^ k) ^ sm1) := by
    rw [pow_comm_swap B k wd, ← size_rhs_pow_k B' lam h wn wd k sm1]
    exact rat_pow_le_pow (rat_pow_nonneg hB0 wd) hBB' k
  have hC1_1 : 1 ≤ C1 := Rat.le_trans hDC0_1 hDC0_C1
  have hDC0_pow : DC0 ≤ C1 ^ (wn + wd) :=
    Rat.le_trans hDC0_C1 (rat_le_pow_of_ge_one hC1_1 (by omega : 1 ≤ wn + wd))
  have hDC0_B' := size_c1_pow_step
    (rat_nonneg_of_ge_one hC1_1) (rat_le_of_lt hB'0) hDC0_pow hN
  exact size_algebra_zero_m
    (rat_nonneg_of_ge_one hDC0_1)
    (rat_pow_nonneg hlam0 (wd * k))
    (rat_pow_nonneg (rat_pow_nonneg hh0 wn) sm1 |> fun _ =>
      rat_pow_nonneg (rat_pow_nonneg (rat_pow_nonneg hh0 wn) k) sm1)
    hBB'_k hDC0_B'

/-- Pure-scalar rational size inequality for Theorem 6.3 (`m ≥ 1` case). -/
theorem theorem_6_3_size_ineq_pos_m
    {wn wd k sm1 : Nat} {D1_pow C0 C1 B B' N_rat P_L P_c P_h lam h : Rat}
    (hwn : 1 ≤ wn) (hwd : 1 ≤ wd)
    (hD1_1 : 1 ≤ D1_pow) (hC0_1 : 1 ≤ C0)
    (hDC0_C1 : D1_pow * C0 ^ wd ≤ C1)
    (hB0 : 0 ≤ B) (hB'0 : 0 < B') (hlam0 : 0 ≤ lam) (hh0 : 0 ≤ h)
    (hN0 : 0 ≤ N_rat) (_hPL0 : 0 ≤ P_L) (hPc : 0 < P_c) (_hPh0 : 0 ≤ P_h)
    (hN : C1 * B' ^ k ≤ N_rat * P_L)
    (hPL_split : P_L ^ (wn + wd) ≤ P_c ^ wd * P_h)
    (hBB' : B ^ wd ≤ B' ^ (wn + wd) * (lam ^ wd * (h ^ wn) ^ sm1)) :
    D1_pow * ((C0 * B ^ k) / P_c) ^ wd ≤
      N_rat ^ (wn + wd) * lam ^ (wd * k) * (P_h * ((h ^ wn) ^ k) ^ sm1) := by
  rw [rat_div_pow (C0 * B ^ k) P_c (rat_ne_zero_of_pos hPc) wd,
      rat_mul_pow C0 (B ^ k) wd]
  have hC0_wd_1 : 1 ≤ C0 ^ wd := by
    have hp := rat_pow_le_pow (by decide : (0 : Rat) ≤ 1) hC0_1 wd
    rw [rat_one_pow] at hp; exact hp
  have hDC0_1 : 1 ≤ D1_pow * C0 ^ wd := by
    have hm := rat_mul_le_mul hD1_1 hC0_wd_1 (by decide : (0 : Rat) ≤ 1) (rat_nonneg_of_ge_one hC0_wd_1)
    rw [Rat.mul_one] at hm; exact hm
  have hcore := theorem_6_3_size_ineq_zero_m hwn hwd hDC0_1 hDC0_C1 hB0 hB'0 hlam0 hh0 hN hBB'
  rw [rat_mul_pow N_rat P_L (wn + wd)] at hcore
  exact size_algebra_pos_m
    (rat_pow_pos hPc wd)
    (rat_pow_nonneg hN0 (wn + wd))
    (rat_pow_nonneg hlam0 (wd * k))
    (rat_pow_nonneg (rat_pow_nonneg (rat_pow_nonneg hh0 wn) k) sm1)
    hcore hPL_split

/-- Page recursion bridge for Theorem 6.3: translates `(s - 1)`-admissibility of `(S, B)` into the
    page hypothesis of Theorem 6.1 for any designated `redCol` with `r - s ≤ redCol.val`. -/
theorem theorem_6_3_page_bridge {r s k : Nat} (hs1 : 1 ≤ s) (hsr : s ≤ r) (hk : 1 ≤ k)
    {S B C0 lam : Rat} (hlam0 : 0 < lam)
    (hPrevRam : ∀ (N_sub k_sub : Nat) (a_sub : Fin (r - (s - 1)) → Nat) (L_sub : Fin (r - (s - 1)) → Rat),
      1 ≤ k_sub →
      (∀ i, 1 ≤ a_sub i) →
      (∀ i, 0 < L_sub i) →
      sumFinRat (r - (s - 1)) L_sub ≤ S →
      C0 * B ^ k_sub ≤ (N_sub : Rat) * prodFinRat (r - (s - 1)) (fun i => L_sub i ^ a_sub i) →
      ∀ col_sub : EdgeColoring r N_sub,
        ∃ i : Fin r, HasMonoClique col_sub i (levelTarget r (s - 1) a_sub k_sub i))
    (a : Fin (r - s) → Nat) (ha : ∀ i, 1 ≤ a i)
    (c_free : Fin (r - s) → Rat) (hc_pos : ∀ i, 0 < c_free i)
    (hc_sum : sumFinRat (r - s) c_free ≤ S - lam)
    (redCol : Fin r) (hm_red : r - s ≤ redCol.val) :
    ∀ (M_sub j : Nat), 1 ≤ j → j ≤ levelTarget r s a k redCol →
      (C0 * B ^ k) / prodFinRat (r - s) (fun i => c_free i ^ a i) ≤ (M_sub : Rat) * lam ^ j →
      ∀ col_sub : EdgeColoring r M_sub,
        ∃ i : Fin r, HasMonoClique col_sub i (if i = redCol then j else levelTarget r s a k i) := by
  intro M_sub j hj1 _hjk hcard col_sub
  let m := r - s
  have hm1 : m + 1 = r - (s - 1) := by dsimp only [m]; omega
  have hPc_pos : 0 < prodFinRat m (fun i => c_free i ^ a i) :=
    prodFinRat_pos (fun i => rat_pow_pos (hc_pos i) (a i))
  let a_sub : Fin (r - (s - 1)) → Nat := fun idx =>
    if h : idx.val < m then a ⟨idx.val, h⟩ else j
  let L_sub : Fin (r - (s - 1)) → Rat := fun idx =>
    if h : idx.val < m then c_free ⟨idx.val, h⟩ else lam
  have ha_sub : ∀ idx, 1 ≤ a_sub idx := by
    intro idx; dsimp only [a_sub]
    by_cases h : idx.val < m <;> simp [h, ha, hj1]
  have hL_sub_pos : ∀ idx, 0 < L_sub idx := by
    intro idx; dsimp only [L_sub]
    by_cases h : idx.val < m <;> simp [h, hc_pos, hlam0]
  have hL_sub_sum : sumFinRat (r - (s - 1)) L_sub ≤ S := by
    rw [sumFinRat_split_at m 1 hm1]
    have hs_first : sumFinRat m (fun i : Fin m => L_sub ⟨i.val, by omega⟩) = sumFinRat m c_free := by
      apply sumFinRat_congr; intro i; dsimp only [L_sub]; simp [i.isLt]
    have hs_second : sumFinRat 1 (fun t : Fin 1 => L_sub ⟨m + t.val, by omega⟩) = lam := by
      simp only [sumFinRat]
      have hnot : ¬ (m + 0 < m) := by omega
      have hval : L_sub ⟨m + 0, by omega⟩ = lam := dite_false_eq hnot
      rw [hval]; grind only
    rw [hs_first, hs_second]
    change sumFinRat (r - s) c_free + lam ≤ S
    grind only
  have hprod_sub : prodFinRat (r - (s - 1)) (fun idx => L_sub idx ^ a_sub idx) =
      prodFinRat m (fun i => c_free i ^ a i) * lam ^ j := by
    rw [prodFinRat_split_at m 1 hm1]
    have hp_first : prodFinRat m (fun i : Fin m => L_sub ⟨i.val, by omega⟩ ^ a_sub ⟨i.val, by omega⟩) =
        prodFinRat m (fun i => c_free i ^ a i) := by
      apply prodFinRat_congr; intro i; dsimp only [L_sub, a_sub]; simp [i.isLt]
    have hp_second : prodFinRat 1 (fun t : Fin 1 => L_sub ⟨m + t.val, by omega⟩ ^ a_sub ⟨m + t.val, by omega⟩) =
        lam ^ j := by
      simp only [prodFinRat, Rat.one_mul]
      have hnot : ¬ (m + 0 < m) := by omega
      have hval1 : L_sub ⟨m + 0, by omega⟩ = lam := dite_false_eq hnot
      have hval2 : a_sub ⟨m + 0, by omega⟩ = j := dite_false_eq hnot
      rw [hval1, hval2]
    rw [hp_first, hp_second]
  have hM_bound : C0 * B ^ k ≤
      (M_sub : Rat) * prodFinRat (r - (s - 1)) (fun idx => L_sub idx ^ a_sub idx) := by
    have hm := (rat_div_le_iff hPc_pos).mp hcard
    rw [hprod_sub]
    change C0 * B ^ k ≤ ((M_sub : Rat) * lam ^ j) * prodFinRat m (fun i => c_free i ^ a i) at hm
    grind only
  let mCol : Fin r := ⟨m, by omega⟩
  obtain ⟨i', hcl'⟩ := hPrevRam M_sub k a_sub L_sub hk ha_sub hL_sub_pos hL_sub_sum hM_bound
    (swapColors mCol redCol col_sub)
  have hcl := hasMonoClique_of_swapColors mCol redCol i' col_sub hcl'
  refine ⟨swapFin mCol redCol i', ?_⟩
  have htgt_eq : levelTarget r (s - 1) a_sub k i' =
      (if swapFin mCol redCol i' = redCol then j else levelTarget r s a k (swapFin mCol redCol i')) := by
    by_cases h1 : i' = mCol
    · subst h1
      have hsw : swapFin mCol redCol mCol = redCol := by unfold swapFin; simp
      rw [hsw]; simp only [↓reduceIte]
      unfold levelTarget; dsimp only [mCol, a_sub]
      have hlt : m < r - (s - 1) := by omega
      have hnot : ¬ (m < m) := Nat.lt_irrefl m
      simp [hlt, hnot]
    · by_cases h2 : i' = redCol
      · subst h2
        have hsw : swapFin mCol i' i' = mCol := by unfold swapFin; simp [h1]
        rw [hsw]
        have hm_ne : mCol ≠ i' := Ne.symm h1
        simp only [hm_ne, ↓reduceIte]
        have hval_ne : i'.val ≠ m := fun hv => h1 (Fin.ext hv)
        have hnot1 : ¬ (i'.val < r - (s - 1)) := by dsimp only [m] at *; omega
        have hnot2 : ¬ (mCol.val < r - s) := by dsimp only [mCol, m]; omega
        unfold levelTarget
        simp [hnot1, hnot2]
      · have hsw : swapFin mCol redCol i' = i' := by unfold swapFin; simp [h1, h2]
        rw [hsw]; simp only [h2, ↓reduceIte]
        have hval_ne : i'.val ≠ m := fun hv => h1 (Fin.ext hv)
        by_cases hlt_m : i'.val < m
        · have hlt1 : i'.val < r - (s - 1) := by omega
          have hlt2 : i'.val < r - s := hlt_m
          unfold levelTarget; dsimp only [a_sub]
          simp [hlt1, hlt2, hlt_m]
        · have hnot1 : ¬ (i'.val < r - (s - 1)) := by omega
          have hnot2 : ¬ (i'.val < r - s) := hlt_m
          unfold levelTarget
          simp [hnot1, hnot2]
  rw [← htgt_eq]
  exact hcl

/-- **Theorem 6.3 (`theorem_6_3_level_step`, Kim–Liu Section 6.2):**
    Given `2 ≤ r`, `1 ≤ s ≤ r`, `(s - 1)`-admissible `(S, B)`, certified `c : KappaCert`,
    and rational `h, T, B'` satisfying the level inequalities of Theorem 6.3,
    `(T, B')` is `s`-admissible. -/
theorem theorem_6_3_level_step {r s : Nat} (hr : 2 ≤ r) (hs1 : 1 ≤ s) (hsr : s ≤ r)
    {S B : Rat} (hprev : LevelAdmissible r (s - 1) S B)
    (c : KappaCert) {h T B' : Rat}
    (_hsp : (s : Rat) * c.p ≤ 1)
    (hlamS : c.lam ≤ S)
    (hh0 : 0 < h)
    (hh_mu : (((s - 1 : Nat) : Rat)) * h ≤ c.mu)
    (hT0 : 0 ≤ T)
    (hTp : T ≤ 1 - (s : Rat) * c.p)
    (hTU : T ^ (c.wn + c.wd) ≤ (S - c.lam) ^ c.wd * (c.mu - (((s - 1 : Nat) : Rat)) * h) ^ c.wn)
    (hB'_gt1 : 1 < B')
    (hBB' : B ^ c.wd ≤ B' ^ (c.wn + c.wd) * (c.lam ^ c.wd * (h ^ c.wn) ^ (s - 1))) :
    LevelAdmissible r s T B' := by
  have hp0 : 0 < c.p := by
    have hpstar := c.p_star_pos
    unfold KappaCert.p_star at hpstar
    have hM_pos : (0 : Rat) < ((c.km * c.wn : Nat) : Rat) := by
      have := kappaCert_M_ge_two c; unfold KappaCert.M at this
      exact_mod_cast (by omega : 0 < c.km * c.wn)
    have := rat_div_pos (by grind only : (0 : Rat) < 1) hM_pos
    grind only
  have hlam0 : 0 < c.lam := c.h_param.2.2.2.2.1
  have hT_le1 : T ≤ 1 := by
    have hs_ge1 : (1 : Rat) ≤ (s : Rat) := by exact_mod_cast hs1
    have := Rat.mul_pos (by grind only : (0 : Rat) < (s : Rat)) hp0
    grind only
  obtain ⟨_, _, hS1, hB1, C0, hC0_1, hPrevRam⟩ := hprev
  obtain ⟨p', D1_pow, hp'0, hp'1, hD1_ge, hThm61⟩ := theorem_6_1_multicolor_weighted_induction c
  have hgap_p : 0 < c.p - p' := by grind only
  have hD1_ge1 : 1 ≤ D1_pow := by
    have hp := rat_pow_le_pow (by grind only) (by grind only : (1 : Rat) ≤ 3) (c.wn + c.wd)
    rw [rat_one_pow] at hp
    exact Rat.le_trans hp hD1_ge
  have hC0_wd_ge1 : 1 ≤ C0 ^ c.wd := by
    have hp := rat_pow_le_pow (by grind only) hC0_1 c.wd
    rw [rat_one_pow] at hp; exact hp
  let C1 := D1_pow * C0 ^ c.wd + 2 + 1 / (c.p - p')
  have hinv_gap_pos : 0 < 1 / (c.p - p') := rat_div_pos (by grind only) hgap_p
  have hDC0_ge1 : 1 ≤ D1_pow * C0 ^ c.wd := by
    have hm := rat_mul_le_mul hD1_ge1 hC0_wd_ge1 (by grind only) (by grind only)
    grind only
  have hDC0_le_C1 : D1_pow * C0 ^ c.wd ≤ C1 := by dsimp only [C1]; grind only
  refine ⟨hsr, hT0, hT_le1, by grind only, C1, by dsimp only [C1]; grind only, ?_⟩
  intro N0 k a0 L hk ha0 hL_pos hL_sum hN0 col0
  let m := r - s
  have hms : m + s = r := by dsimp only [m]; omega
  change ∀ i : Fin m, 1 ≤ a0 i at ha0
  change ∀ i : Fin m, 0 < L i at hL_pos
  change sumFinRat m L ≤ T at hL_sum
  change C1 * B' ^ k ≤ (N0 : Rat) * prodFinRat m (fun i => L i ^ a0 i) at hN0
  have hL_le1 : ∀ i : Fin m, L i ≤ 1 := by
    intro i
    have hs : sumFinRat m (fun j => if j = i then L i else 0) ≤ sumFinRat m L := by
      apply sumFinRat_le; intro j
      by_cases hj : j = i
      · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
      · simp only [hj, ↓reduceIte]; have := hL_pos j; grind only
    rw [sumFinRat_single] at hs
    grind only
  have hloop : ∀ (fuel N : Nat) (a : Fin m → Nat),
      (∀ i, 1 ≤ a i) →
      sumFinNat m a < fuel →
      C1 * B' ^ k ≤ (N : Rat) * prodFinRat m (fun i => L i ^ a i) →
      ∀ col : EdgeColoring r N,
        ∃ i : Fin r, HasMonoClique col i (levelTarget r s a k i) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ hfuel; omega
    | succ fuel ih =>
      intro N a ha hfuel hN col
      -- Establish `2 ≤ N` and `1 + 1 / (c.p - p') ≤ (N : Rat)` from `C1 < C1 * B'^k ≤ N`:
      have hB'k_gt1 : 1 < B' ^ k := by
        have hp := rat_pow_lt_pow (by grind only) hB'_gt1 hk
        rw [rat_one_pow] at hp; exact hp
      have hC1_lt_CB : C1 < C1 * B' ^ k := by
        have hm := rat_mul_lt_mul_left hB'k_gt1 (by dsimp only [C1]; grind only : 0 < C1)
        grind only
      have hPL_le1 : prodFinRat m (fun i => L i ^ a i) ≤ 1 := by
        apply prodFinRat_le_one
        · intro i; have := hL_pos i; exact rat_pow_nonneg (by grind only) _
        · intro i; have := hL_pos i
          exact rat_pow_le_one (by grind only) (hL_le1 i) (a i)
      have hN_prod_le : (N : Rat) * prodFinRat m (fun i => L i ^ a i) ≤ (N : Rat) := by
        have hm := rat_mul_le_mul_left hPL_le1 (by exact_mod_cast Nat.zero_le N : (0 : Rat) ≤ (N : Rat))
        grind only
      have hC1_lt_N : C1 < (N : Rat) := by grind only
      have hN_gt3 : (3 : Rat) < (N : Rat) := by dsimp only [C1] at hC1_lt_N; grind only
      have hN_ge2 : 2 ≤ N := by
        have hnat : 3 < N := by exact_mod_cast hN_gt3
        omega
      have hN_thresh : 1 + 1 / (c.p - p') ≤ (N : Rat) := by
        dsimp only [C1] at hC1_lt_N; grind only
      -- Base case 1: if some free color has `a i0 = 1`, any single vertex is a monochromatic `K_1`:
      by_cases hex1 : ∃ i0 : Fin m, a i0 = 1
      · obtain ⟨i0, hai0⟩ := hex1
        let c0 : Fin r := ⟨i0.val, by omega⟩
        refine ⟨c0, ?_⟩
        have htgt : levelTarget r s a k c0 = 1 := by
          unfold levelTarget; dsimp only [c0]
          have hlt : i0.val < r - s := i0.isLt
          simp [hlt, hai0]
        rw [htgt]
        exact hasMonoClique_one col c0 (by omega)
      · have ha_ge2 : ∀ i : Fin m, 2 ≤ a i := fun i =>
          Classical.byContradiction fun hlt2 => hex1 ⟨i, by have := ha i; omega⟩
        -- Case 2: some vertex `v` has `≥ L_i * N` neighbors in some free color `i`:
        by_cases hdeg : ∃ (i_deg : Fin m) (v : Fin N),
            L i_deg * (N : Rat) ≤
              ((maskCard (fun u => (colorGraph col ⟨i_deg.val, by omega⟩).adj v u) : Nat) : Rat)
        · obtain ⟨i_deg, v, hv_deg⟩ := hdeg
          let c_deg : Fin r := ⟨i_deg.val, by omega⟩
          let S_v : Fin N → Bool := fun u => (colorGraph col c_deg).adj v u
          let a' : Fin m → Nat := fun j => if j = i_deg then a j - 1 else a j
          have ha'1 : ∀ j : Fin m, 1 ≤ a' j := by
            intro j; dsimp only [a']
            by_cases hj : j = i_deg
            · subst hj; simp only [↓reduceIte]; have := ha_ge2 j; omega
            · simp only [hj, ↓reduceIte]; exact ha j
          have hfuel' : sumFinNat m a' < fuel := by
            have hdec := sum_decr_coord a i_deg (ha i_deg)
            dsimp only [a']; omega
          have hN'_bound : C1 * B' ^ k ≤
              ((maskCard S_v : Nat) : Rat) * prodFinRat m (fun j => L j ^ a' j) := by
            have hp_dec := prodFinRat_decr_at L a i_deg (ha i_deg)
            change prodFinRat m (fun j => L j ^ a j) = L i_deg * prodFinRat m (fun j => L j ^ a' j) at hp_dec
            rw [hp_dec] at hN
            have hP'_nn : 0 ≤ prodFinRat m (fun j => L j ^ a' j) :=
              prodFinRat_nonneg (fun j => rat_pow_nonneg (by have := hL_pos j; grind only) _)
            have hm := rat_mul_le_mul_right hv_deg hP'_nn
            have hassoc : (N : Rat) * (L i_deg * prodFinRat m (fun j => L j ^ a' j)) =
                (L i_deg * (N : Rat)) * prodFinRat m (fun j => L j ^ a' j) := by grind only
            rw [hassoc] at hN
            exact Rat.le_trans hN hm
          obtain ⟨col_found, hcl_ind⟩ := ih (maskCard S_v) a' ha'1 hfuel' hN'_bound
            (inducedColoring col S_v)
          have hcl_in := hasMonoCliqueIn_of_induced col S_v col_found hcl_ind
          by_cases hsame : col_found = c_deg
          · subst hsame
            have htgt_a' : levelTarget r s a' k c_deg = a i_deg - 1 := by
              unfold levelTarget; dsimp only [c_deg, a']
              have hlt : i_deg.val < r - s := i_deg.isLt
              simp [hlt]
            have htgt_a : levelTarget r s a k c_deg = (a i_deg - 1) + 1 := by
              unfold levelTarget; dsimp only [c_deg]
              have hlt : i_deg.val < r - s := i_deg.isLt
              have h2 := ha_ge2 i_deg
              rw [dite_true_eq hlt]
              have heq_idx : (⟨i_deg.val, hlt⟩ : Fin m) = i_deg := rfl
              rw [heq_idx]; omega
            rw [htgt_a'] at hcl_in
            have hext := hasMonoCliqueIn_extend_pivot (S := fun _ => true) (S' := S_v)
              (fun _ _ => rfl) (v := v) rfl
              (fun u hu => by
                dsimp only [S_v, colorGraph] at hu
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
                exact ⟨fun h => hu.1 h.symm, hu.2⟩)
              hcl_in
            refine ⟨c_deg, ?_⟩
            rw [htgt_a, HasMonoClique, hasMonoCliqueIn_iff_colorGraph]
            exact hasClique_of_hasCliqueIn ((hasMonoCliqueIn_iff_colorGraph col _ c_deg _).mp hext)
          · refine ⟨col_found, ?_⟩
            have htgt_same : levelTarget r s a' k col_found = levelTarget r s a k col_found := by
              unfold levelTarget; dsimp only [a']
              by_cases hlt : col_found.val < r - s
              · have hne_idx : (⟨col_found.val, hlt⟩ : Fin m) ≠ i_deg := by
                  intro heq
                  apply hsame
                  apply Fin.ext
                  exact congrArg (fun x => x.val) heq
                simp [hlt, hne_idx]
              · simp [hlt]
            rw [htgt_same] at hcl_in
            rw [HasMonoClique, hasMonoCliqueIn_iff_colorGraph]
            exact hasClique_of_hasCliqueIn ((hasMonoCliqueIn_iff_colorGraph col _ col_found _).mp hcl_in)
        · -- Case 3: every vertex has `< L_i * N` neighbors in every free color `i : Fin m`:
          have hno_deg : ∀ (i : Fin m) (v : Fin N),
              ((maskCard (fun u => (colorGraph col ⟨i.val, by omega⟩).adj v u) : Nat) : Rat) <
                L i * (N : Rat) := fun i v =>
            Classical.byContradiction fun hge => hdeg ⟨i, v, by grind only⟩
          obtain ⟨redCol, hm_red, hdens_red⟩ := exists_dense_color_in_I hms hs1 hN_ge2 col
            hT0 hTp hp0 hL_sum hN_thresh hp'1 hno_deg
          let ell : Fin r → Nat := levelTarget r s a k
          have hell1 : ∀ i : Fin r, 1 ≤ ell i := by
            intro i; dsimp only [ell]; unfold levelTarget
            by_cases hlt : i.val < r - s <;> simp [hlt, ha, hk]
          have hell_red : ell redCol = k := by
            dsimp only [ell]; unfold levelTarget
            have hnot : ¬ (redCol.val < r - s) := by dsimp only [m] at hm_red; omega
            simp [hnot]
          by_cases hm0 : m = 0
          · -- Subcase 3a: `m = 0` (`s = r`, no free colors):
            let c_free0 : Fin (r - s) → Rat := fun _ => 1
            have hc0_pos : ∀ i : Fin (r - s), 0 < c_free0 i := fun i => by
              exfalso; have := i.isLt; dsimp only [m] at hm0; omega
            have hc0_sum : sumFinRat (r - s) c_free0 ≤ S - c.lam := by
              have hz : ∀ (n : Nat), n = 0 → ∀ (f : Fin n → Rat), sumFinRat n f = 0 := by
                intro n hn; subst hn; intro _; rfl
              rw [hz (r - s) hm0 c_free0]; grind only
            have hPc0 : prodFinRat (r - s) (fun i => c_free0 i ^ a i) = 1 := by
              have hz : ∀ (n : Nat), n = 0 → ∀ (f : Fin n → Rat), prodFinRat n f = 1 := by
                intro n hn; subst hn; intro _; rfl
              exact hz (r - s) hm0 _
            have hPL0_eq1 : prodFinRat m (fun i => L i ^ a i) = 1 := by
              have hz : ∀ (n : Nat), n = 0 → ∀ (f : Fin n → Rat), prodFinRat n f = 1 := by
                intro n hn; subst hn; intro _; rfl
              exact hz m hm0 _
            rw [hPL0_eq1, Rat.mul_one] at hN
            let C_page := C0 * B ^ k
            have hCpage_1 : 1 ≤ C_page := by
              dsimp only [C_page]
              have hBk1 : 1 ≤ B ^ k := by
                have hp := rat_pow_le_pow (by grind only) hB1 k
                rw [rat_one_pow] at hp; exact hp
              have hm := rat_mul_le_mul hC0_1 hBk1 (by grind only) (by grind only)
              grind only
            have hPage := theorem_6_3_page_bridge hs1 hsr hk hlam0 hPrevRam a ha c_free0 hc0_pos hc0_sum redCol hm_red
            rw [hPc0, rat_div_one_eq] at hPage
            let h_all : Fin r → Rat := fun _ => h
            have hsr_eq : s = r := by dsimp only [m] at hm0; omega
            have hh_sum_all : sumFinRat r (fun i => if i = redCol then 0 else h_all i) ≤ c.mu := by
              dsimp only [h_all]
              rw [sumFinRat_const_except (by omega : 1 ≤ r) redCol h, ← hsr_eq]
              exact hh_mu
            have hP_nr_eq : prodFinRat r (fun i => if i = redCol then 1 else (h_all i ^ c.wn) ^ ell i) =
                ((h ^ c.wn) ^ k) ^ (s - 1) := by
              have hcongr : prodFinRat r (fun i => if i = redCol then 1 else (h_all i ^ c.wn) ^ ell i) =
                  prodFinRat r (fun i => if i = redCol then 1 else (h ^ c.wn) ^ k) := by
                apply prodFinRat_congr; intro i
                have hi_k : ell i = k := by
                  dsimp only [ell]; unfold levelTarget
                  have hnot : ¬ (i.val < r - s) := by omega
                  simp [hnot]
                rw [hi_k]
              rw [hcongr, prodFinRat_const_except (by omega : 1 ≤ r) redCol ((h ^ c.wn) ^ k), ← hsr_eq]
            have hsize61 : D1_pow * C_page ^ c.wd ≤
                (N : Rat) ^ (c.wn + c.wd) * c.lam ^ (c.wd * ell redCol) *
                  prodFinRat r (fun i => if i = redCol then 1 else (h_all i ^ c.wn) ^ ell i) := by
              rw [hell_red, hP_nr_eq]
              have hlhs : D1_pow * C_page ^ c.wd = (D1_pow * C0 ^ c.wd) * (B ^ k) ^ c.wd := by
                dsimp only [C_page]; rw [rat_mul_pow]; grind only
              rw [hlhs]
              exact theorem_6_3_size_ineq_zero_m c.h_nat.1 c.h_nat.2.1 hDC0_ge1 hDC0_le_C1
                (rat_nonneg_of_ge_one hB1) (rat_pos_of_gt_one hB'_gt1)
                (rat_le_of_lt hlam0) (rat_le_of_lt hh0) hN hBB'
            exact hThm61 hr col redCol ell h_all C_page hell1 (fun _ _ => hh0) hh_sum_all hCpage_1
              hPage hdens_red hsize61
          · -- Subcase 3b: `1 ≤ m` (`s < r`, at least one free color):
            have hm1_pos : 1 ≤ m := by omega
            let i_first : Fin m := ⟨0, hm1_pos⟩
            have hT_pos : 0 < T := by
              have hLi0 := hL_pos i_first
              have hs : sumFinRat m (fun j => if j = i_first then L i_first else 0) ≤ sumFinRat m L := by
                apply sumFinRat_le; intro j
                by_cases hj : j = i_first
                · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
                · simp only [hj, ↓reduceIte]; have := hL_pos j; grind only
              rw [sumFinRat_single] at hs
              grind only
            let dS := S - c.lam
            let dM := c.mu - (((s - 1 : Nat) : Rat)) * h
            have hTp_pos : 0 < T ^ (c.wn + c.wd) := rat_pow_pos hT_pos _
            have hdS_pos : 0 < dS := by
              exact Classical.byContradiction fun hle => by
                have hz : dS = 0 := by dsimp only [dS] at *; grind only
                have hpz : dS ^ c.wd = 0 := by rw [hz]; exact rat_zero_pow c.h_nat.2.1
                change T ^ (c.wn + c.wd) ≤ dS ^ c.wd * dM ^ c.wn at hTU
                rw [hpz, Rat.zero_mul] at hTU
                grind only
            have hdM_pos : 0 < dM := by
              exact Classical.byContradiction fun hle => by
                have hz : dM = 0 := by dsimp only [dM] at *; grind only
                have hpz : dM ^ c.wn = 0 := by rw [hz]; exact rat_zero_pow c.h_nat.1
                change T ^ (c.wn + c.wd) ≤ dS ^ c.wd * dM ^ c.wn at hTU
                rw [hpz, Rat.mul_zero] at hTU
                grind only
            let c_free : Fin m → Rat := fun i => (dS * L i) / T
            let h_free : Fin m → Rat := fun i => (dM * L i) / T
            have hc_pos : ∀ i : Fin m, 0 < c_free i :=
              fun i => rat_div_pos (Rat.mul_pos hdS_pos (hL_pos i)) hT_pos
            have hh_free_pos : ∀ i : Fin m, 0 < h_free i :=
              fun i => rat_div_pos (Rat.mul_pos hdM_pos (hL_pos i)) hT_pos
            have hc_sum : sumFinRat m c_free ≤ dS := by
              have hrew : sumFinRat m c_free = (dS / T) * sumFinRat m L := by
                rw [← sumFinRat_mul_left]
                apply sumFinRat_congr; intro i; dsimp only [c_free]
                exact rat_mul_div_assoc dS (L i) T
              rw [hrew]
              have hm_le := rat_mul_le_mul_left hL_sum (rat_div_nonneg (rat_le_of_lt hdS_pos) hT_pos)
              have hcan : (dS / T) * T = dS := rat_div_mul_cancel (rat_ne_zero_of_pos hT_pos)
              rw [hcan] at hm_le; exact hm_le
            have hh_free_sum : sumFinRat m h_free ≤ dM := by
              have hrew : sumFinRat m h_free = (dM / T) * sumFinRat m L := by
                rw [← sumFinRat_mul_left]
                apply sumFinRat_congr; intro i; dsimp only [h_free]
                exact rat_mul_div_assoc dM (L i) T
              rw [hrew]
              have hm_le := rat_mul_le_mul_left hL_sum (rat_div_nonneg (rat_le_of_lt hdM_pos) hT_pos)
              have hcan : (dM / T) * T = dM := rat_div_mul_cancel (rat_ne_zero_of_pos hT_pos)
              rw [hcan] at hm_le; exact hm_le
            have hc_le1 : ∀ i : Fin m, c_free i ≤ 1 := by
              intro i
              have hs : sumFinRat m (fun j => if j = i then c_free i else 0) ≤ sumFinRat m c_free := by
                apply sumFinRat_le; intro j
                by_cases hj : j = i
                · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
                · simp only [hj, ↓reduceIte]; have := hc_pos j; grind only
              rw [sumFinRat_single] at hs
              have hdS_le1 : dS ≤ 1 := by dsimp only [dS]; grind only
              grind only
            let P_c := prodFinRat m (fun i => c_free i ^ a i)
            let P_h := prodFinRat m (fun i => (h_free i ^ c.wn) ^ a i)
            let P_L := prodFinRat m (fun i => L i ^ a i)
            have hPc_pos : 0 < P_c := prodFinRat_pos (fun i => rat_pow_pos (hc_pos i) (a i))
            have hPc_le1 : P_c ≤ 1 := by
              dsimp only [P_c]; apply prodFinRat_le_one
              · intro i; have := hc_pos i; exact rat_pow_nonneg (by grind only) _
              · intro i; have := hc_pos i
                exact rat_pow_le_one (by grind only) (hc_le1 i) (a i)
            let C_page := (C0 * B ^ k) / P_c
            have hCpage_1 : 1 ≤ C_page := by
              dsimp only [C_page]; rw [rat_le_div_iff hPc_pos]
              have hBk1 : 1 ≤ B ^ k := by
                have hp := rat_pow_le_pow (by grind only) hB1 k
                rw [rat_one_pow] at hp; exact hp
              have hm := rat_mul_le_mul hC0_1 hBk1 (by grind only) (by grind only)
              grind only
            have hPage := theorem_6_3_page_bridge hs1 hsr hk hlam0 hPrevRam a ha c_free hc_pos hc_sum redCol hm_red
            let h_all : Fin r → Rat := fun i => if hi : i.val < m then h_free ⟨i.val, hi⟩ else h
            have hh_all_pos : ∀ i : Fin r, i ≠ redCol → 0 < h_all i := by
              intro i _; dsimp only [h_all]
              by_cases hi : i.val < m <;> simp [hi, hh_free_pos, hh0]
            let redIdx : Fin s := ⟨redCol.val - m, by omega⟩
            have hh_all_sum : sumFinRat r (fun i => if i = redCol then 0 else h_all i) ≤ c.mu := by
              rw [sumFinRat_split_at m s hms]
              have hs1_eq : sumFinRat m (fun i : Fin m =>
                  if (⟨i.val, by omega⟩ : Fin r) = redCol then 0 else h_all ⟨i.val, by omega⟩) =
                  sumFinRat m h_free := by
                apply sumFinRat_congr; intro i
                have hne : (⟨i.val, by omega⟩ : Fin r) ≠ redCol := by
                  intro heq; have hv := congrArg (fun x => x.val) heq; dsimp only at hv; have := i.isLt; omega
                simp only [hne, ↓reduceIte, h_all, i.isLt, ↓reduceDIte]
              have hs2_eq : sumFinRat s (fun j : Fin s =>
                  if (⟨m + j.val, by omega⟩ : Fin r) = redCol then 0 else h_all ⟨m + j.val, by omega⟩) =
                  (((s - 1 : Nat) : Rat)) * h := by
                have hcongr : sumFinRat s (fun j : Fin s =>
                    if (⟨m + j.val, by omega⟩ : Fin r) = redCol then 0 else h_all ⟨m + j.val, by omega⟩) =
                    sumFinRat s (fun j : Fin s => if j = redIdx then 0 else h) := by
                  apply sumFinRat_congr; intro j
                  have hnot : ¬ (m + j.val < m) := by omega
                  by_cases hj : j = redIdx
                  · have heq : (⟨m + j.val, by omega⟩ : Fin r) = redCol := by
                      apply Fin.ext; dsimp only
                      have hjv := congrArg (fun x => x.val) hj; dsimp only [redIdx] at hjv; omega
                    rw [ite_true_eq heq, ite_true_eq hj]
                  · have hne : (⟨m + j.val, by omega⟩ : Fin r) ≠ redCol := by
                      intro heq; apply hj; apply Fin.ext; dsimp only [redIdx]
                      have hv := congrArg (fun x => x.val) heq; dsimp only at hv; omega
                    rw [ite_false_eq hne, ite_false_eq hj]
                    exact dite_false_eq hnot
                rw [hcongr, sumFinRat_const_except hs1 redIdx h]
              rw [hs1_eq, hs2_eq]
              dsimp only [dM] at hh_free_sum
              grind only
            have hP_nr_eq : prodFinRat r (fun i => if i = redCol then 1 else (h_all i ^ c.wn) ^ ell i) =
                P_h * ((h ^ c.wn) ^ k) ^ (s - 1) := by
              rw [prodFinRat_split_at m s hms]
              have hp1_eq : prodFinRat m (fun i : Fin m =>
                  if (⟨i.val, by omega⟩ : Fin r) = redCol then 1
                  else (h_all ⟨i.val, by omega⟩ ^ c.wn) ^ ell ⟨i.val, by omega⟩) = P_h := by
                dsimp only [P_h]; apply prodFinRat_congr; intro i
                have hne : (⟨i.val, by omega⟩ : Fin r) ≠ redCol := by
                  intro heq; have hv := congrArg (fun x => x.val) heq; dsimp only at hv; have := i.isLt; omega
                have hlt_rs : i.val < r - s := i.isLt
                have hell_i : ell ⟨i.val, by omega⟩ = a i := by
                  dsimp only [ell]; unfold levelTarget; exact dite_true_eq hlt_rs
                have hhall_i : h_all ⟨i.val, by omega⟩ = h_free i := dite_true_eq i.isLt
                rw [ite_false_eq hne, hhall_i, hell_i]
              have hp2_eq : prodFinRat s (fun j : Fin s =>
                  if (⟨m + j.val, by omega⟩ : Fin r) = redCol then 1
                  else (h_all ⟨m + j.val, by omega⟩ ^ c.wn) ^ ell ⟨m + j.val, by omega⟩) =
                  ((h ^ c.wn) ^ k) ^ (s - 1) := by
                have hcongr : prodFinRat s (fun j : Fin s =>
                    if (⟨m + j.val, by omega⟩ : Fin r) = redCol then 1
                    else (h_all ⟨m + j.val, by omega⟩ ^ c.wn) ^ ell ⟨m + j.val, by omega⟩) =
                    prodFinRat s (fun j : Fin s => if j = redIdx then 1 else (h ^ c.wn) ^ k) := by
                  apply prodFinRat_congr; intro j
                  have hnot : ¬ (m + j.val < m) := by omega
                  have hnot_rs : ¬ (m + j.val < r - s) := hnot
                  have hell_j : ell ⟨m + j.val, by omega⟩ = k := by
                    dsimp only [ell]; unfold levelTarget; exact dite_false_eq hnot_rs
                  by_cases hj : j = redIdx
                  · have heq : (⟨m + j.val, by omega⟩ : Fin r) = redCol := by
                      apply Fin.ext; dsimp only
                      have hjv := congrArg (fun x => x.val) hj; dsimp only [redIdx] at hjv; omega
                    rw [ite_true_eq heq, ite_true_eq hj]
                  · have hne : (⟨m + j.val, by omega⟩ : Fin r) ≠ redCol := by
                      intro heq; apply hj; apply Fin.ext; dsimp only [redIdx]
                      have hv := congrArg (fun x => x.val) heq; dsimp only at hv; omega
                    have hhall_j : h_all ⟨m + j.val, by omega⟩ = h := dite_false_eq hnot
                    rw [ite_false_eq hne, ite_false_eq hj, hhall_j, hell_j]
                rw [hcongr, prodFinRat_const_except hs1 redIdx ((h ^ c.wn) ^ k)]
              rw [hp1_eq, hp2_eq]
            have hPL_split : P_L ^ (c.wn + c.wd) ≤ P_c ^ c.wd * P_h := by
              dsimp only [P_L, P_c, P_h]
              rw [prodFinRat_pow m (fun i => L i ^ a i) (c.wn + c.wd),
                  prodFinRat_pow m (fun i => c_free i ^ a i) c.wd,
                  ← prodFinRat_mul]
              apply prodFinRat_le
              · intro i
                exact rat_pow_nonneg (rat_pow_nonneg (rat_le_of_lt (hL_pos i)) _) _
              · intro i
                rw [← rat_pow_mul (L i) (a i) (c.wn + c.wd), Nat.mul_comm (a i) (c.wn + c.wd),
                    rat_pow_mul (L i) (c.wn + c.wd) (a i),
                    ← rat_pow_mul (c_free i) (a i) c.wd, Nat.mul_comm (a i) c.wd,
                    rat_pow_mul (c_free i) c.wd (a i),
                    ← rat_mul_pow (c_free i ^ c.wd) (h_free i ^ c.wn) (a i)]
                have hfac := level_free_coeff_pow_ge hT_pos hdS_pos hdM_pos (hL_pos i) hTU
                exact rat_pow_le_pow
                  (rat_pow_nonneg (rat_le_of_lt (hL_pos i)) _)
                  hfac (a i)
            have hsize61 : D1_pow * C_page ^ c.wd ≤
                (N : Rat) ^ (c.wn + c.wd) * c.lam ^ (c.wd * ell redCol) *
                  prodFinRat r (fun i => if i = redCol then 1 else (h_all i ^ c.wn) ^ ell i) := by
              rw [hell_red, hP_nr_eq]
              exact theorem_6_3_size_ineq_pos_m c.h_nat.1 c.h_nat.2.1 hD1_ge1 hC0_1 hDC0_le_C1
                (rat_nonneg_of_ge_one hB1) (rat_pos_of_gt_one hB'_gt1)
                (rat_le_of_lt hlam0) (rat_le_of_lt hh0)
                (by exact_mod_cast Nat.zero_le N)
                (prodFinRat_nonneg (fun i => rat_pow_nonneg (rat_le_of_lt (hL_pos i)) _))
                hPc_pos
                (prodFinRat_nonneg (fun i => rat_pow_nonneg (rat_pow_nonneg (rat_le_of_lt (hh_free_pos i)) _) _))
                hN hPL_split hBB'
            exact hThm61 hr col redCol ell h_all C_page hell1 hh_all_pos hh_all_sum hCpage_1
              hPage hdens_red hsize61
  exact hloop (sumFinNat m a0 + 1) N0 a0 ha0 (Nat.lt_succ_self _) hN0 col0

/-! ## Section 4: Theorem 1.2 (`R_3(k) ≤ 24.24^k` and `R_4(k) ≤ 249.23^k`, Kim–Liu Table 1) -/

/-- **Theorem 1.2, Part 1 (`kim_liu_theorem_1_2_three_colors_24_24`, Kim–Liu Section 1 & Table 1):**
    For every sufficiently large integer $k$, $R_3(k) \le 24.24^k$ (`2424 / 100 = 24.24`). -/
theorem kim_liu_theorem_1_2_three_colors_24_24 :
    ∃ K₃ : Nat, 1 ≤ K₃ ∧
      ∀ (k N : Nat), K₃ ≤ k →
        100 ^ k * N ≥ 2424 ^ k →
        ∀ col : EdgeColoring 3 N, ∃ i : Fin 3, HasMonoClique col i k := by
  have hlvl0 : LevelAdmissible 3 0 1 1 := zero_admissible_one_one (by decide)
  -- Level `s = 1`: `(1, 1) → (51/125, 317/200) = (0.408, 1.585)` via `r3_s1_cert`, `h = 31/100`:
  have hlvl1 : LevelAdmissible 3 1 ((51 : Rat) / 125) ((317 : Rat) / 200) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl0 r3_s1_cert
      (h := (31 : Rat) / 100) (T := (51 : Rat) / 125) (B' := (317 : Rat) / 200)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change (1 : Rat) * ((59 : Rat) / 100) ≤ 1; grind only
    · change ((21 : Rat) / 100) ≤ 1; grind only
    · grind only
    · change (0 : Rat) * ((31 : Rat) / 100) ≤ ((31 : Rat) / 100); grind only
    · grind only
    · change ((51 : Rat) / 125) ≤ 1 - (1 : Rat) * ((59 : Rat) / 100); grind only
    · change ((51 : Rat) / 125) ^ 339 ≤
        (1 - ((21 : Rat) / 100)) ^ 100 * (((31 : Rat) / 100) - (0 : Rat) * ((31 : Rat) / 100)) ^ 239
      have heq1 : (1 : Rat) - ((21 : Rat) / 100) = ((79 : Rat) / 100) := by grind only
      have heq2 : ((31 : Rat) / 100) - (0 : Rat) * ((31 : Rat) / 100) = ((31 : Rat) / 100) := by grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 51 125 339 79 100 100 31 100 239
        (by decide) (by decide) (by decide) (by decide)
    · grind only
    · change (1 : Rat) ^ 100 ≤
        ((317 : Rat) / 200) ^ 339 * (((21 : Rat) / 100) ^ 100 * (((31 : Rat) / 100) ^ 239) ^ 0)
      have heq1 : (1 : Rat) = (1 : Rat) / (1 : Rat) := by grind only
      conv => lhs; rw [heq1]
      exact rat_pow_le_Bprime_of_nat 1 1 100 317 200 339 21 100 31 100 239 0
        (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Level `s = 2`: `(51/125, 317/200) → (9/50, 5363/1000) = (0.18, 5.363)` via `r3_s2_cert`, `h = 37/100`:
  have hlvl2 : LevelAdmissible 3 2 ((9 : Rat) / 50) ((5363 : Rat) / 1000) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl1 r3_s2_cert
      (h := (37 : Rat) / 100) (T := (9 : Rat) / 50) (B' := (5363 : Rat) / 1000)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change (2 : Rat) * ((41 : Rat) / 100) ≤ 1; grind only
    · change ((1 : Rat) / 5) ≤ ((51 : Rat) / 125); grind only
    · grind only
    · change (1 : Rat) * ((37 : Rat) / 100) ≤ ((51 : Rat) / 100); grind only
    · grind only
    · change ((9 : Rat) / 50) ≤ 1 - (2 : Rat) * ((41 : Rat) / 100); grind only
    · change ((9 : Rat) / 50) ^ 157 ≤
        (((51 : Rat) / 125) - ((1 : Rat) / 5)) ^ 100 *
          (((51 : Rat) / 100) - (1 : Rat) * ((37 : Rat) / 100)) ^ 57
      have heq1 : ((51 : Rat) / 125) - ((1 : Rat) / 5) = ((26 : Rat) / 125) := by grind only
      have heq2 : ((51 : Rat) / 100) - (1 : Rat) * ((37 : Rat) / 100) = ((7 : Rat) / 50) := by grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 9 50 157 26 125 100 7 50 57
        (by decide) (by decide) (by decide) (by decide)
    · grind only
    · change ((317 : Rat) / 200) ^ 100 ≤
        ((5363 : Rat) / 1000) ^ 157 * (((1 : Rat) / 5) ^ 100 * (((37 : Rat) / 100) ^ 57) ^ 1)
      exact rat_pow_le_Bprime_of_nat 317 200 100 5363 1000 157 1 5 37 100 57 1
        (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Level `s = 3`: `(9/50, 5363/1000) → (0, 24239/1000) = (0, 24.239)` via `r3_s3_cert`, `h = 29/100`:
  have hlvl3 : LevelAdmissible 3 3 0 ((24239 : Rat) / 1000) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl2 r3_s3_cert
      (h := (29 : Rat) / 100) (T := 0) (B' := (24239 : Rat) / 1000)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change (3 : Rat) * ((1 : Rat) / 3) ≤ 1; grind only
    · change ((9 : Rat) / 50) ≤ ((9 : Rat) / 50); exact Rat.le_refl
    · grind only
    · change (2 : Rat) * ((29 : Rat) / 100) ≤ ((29 : Rat) / 50); grind only
    · exact Rat.le_refl
    · change (0 : Rat) ≤ 1 - (3 : Rat) * ((1 : Rat) / 3); grind only
    · rw [rat_zero_pow (by decide : 1 ≤ r3_s3_cert.wn + r3_s3_cert.wd)]
      exact Rat.mul_nonneg (rat_pow_nonneg (by change 0 ≤ (9 : Rat) / 50 - (9 : Rat) / 50; grind only) _)
        (rat_pow_nonneg (by change 0 ≤ (29 : Rat) / 50 - (2 : Rat) * ((29 : Rat) / 100); grind only) _)
    · grind only
    · change ((5363 : Rat) / 1000) ^ 100 ≤
        ((24239 : Rat) / 1000) ^ 129 * (((9 : Rat) / 50) ^ 100 * (((29 : Rat) / 100) ^ 29) ^ 2)
      exact rat_pow_le_Bprime_of_nat 5363 1000 100 24239 1000 129 9 50 29 100 29 2
        (by decide) (by decide) (by decide) (by decide) (by decide)
  exact diagonal_multicolor_of_level_r (num := 2424) (den := 100) (by decide) hlvl3 (by grind only)

/-- **Theorem 1.2, Part 2 (`kim_liu_theorem_1_2_four_colors_249_23`, Kim–Liu Section 1 & Table 1):**
    For every sufficiently large integer $k$, $R_4(k) \le 249.23^k$ (`24923 / 100 = 249.23`). -/
theorem kim_liu_theorem_1_2_four_colors_249_23 :
    ∃ K₄ : Nat, 1 ≤ K₄ ∧
      ∀ (k N : Nat), K₄ ≤ k →
        100 ^ k * N ≥ 24923 ^ k →
        ∀ col : EdgeColoring 4 N, ∃ i : Fin 4, HasMonoClique col i k := by
  have hlvl0 : LevelAdmissible 4 0 1 1 := zero_admissible_one_one (by decide)
  -- Level `s = 1`: `(1, 1) → (66/125, 1003/500) = (0.528, 2.006)` via `r4_s1_cert`, `h = 411/1000`:
  have hlvl1 : LevelAdmissible 4 1 ((66 : Rat) / 125) ((1003 : Rat) / 500) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl0 r4_s1_cert
      (h := (411 : Rat) / 1000) (T := (66 : Rat) / 125) (B' := (1003 : Rat) / 500)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change (1 : Rat) * ((59 : Rat) / 125) ≤ 1; grind only
    · change ((61 : Rat) / 500) ≤ 1; grind only
    · grind only
    · change (0 : Rat) * ((411 : Rat) / 1000) ≤ ((411 : Rat) / 1000); grind only
    · grind only
    · change ((66 : Rat) / 125) ≤ 1 - (1 : Rat) * ((59 : Rat) / 125); grind only
    · change ((66 : Rat) / 125) ^ 1511 ≤
        (1 - ((61 : Rat) / 500)) ^ 500 *
          (((411 : Rat) / 1000) - (0 : Rat) * ((411 : Rat) / 1000)) ^ 1011
      have heq1 : (1 : Rat) - ((61 : Rat) / 500) = ((439 : Rat) / 500) := by grind only
      have heq2 : ((411 : Rat) / 1000) - (0 : Rat) * ((411 : Rat) / 1000) = ((411 : Rat) / 1000) := by
        grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 66 125 1511 439 500 500 411 1000 1011
        (by decide) (by decide) (by decide) (by decide)
    · grind only
    · change (1 : Rat) ^ 500 ≤
        ((1003 : Rat) / 500) ^ 1511 * (((61 : Rat) / 500) ^ 500 * (((411 : Rat) / 1000) ^ 1011) ^ 0)
      have heq1 : (1 : Rat) = (1 : Rat) / (1 : Rat) := by grind only
      conv => lhs; rw [heq1]
      exact rat_pow_le_Bprime_of_nat 1 1 500 1003 500 1511 61 500 411 1000 1011 0
        (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Level `s = 2`: `(66/125, 1003/500) → (83/250, 1058/125) = (0.332, 8.464)` via `r4_s2_cert`, `h = 61/200`:
  have hlvl2 : LevelAdmissible 4 2 ((83 : Rat) / 250) ((1058 : Rat) / 125) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl1 r4_s2_cert
      (h := (61 : Rat) / 200) (T := (83 : Rat) / 250) (B' := (1058 : Rat) / 125)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change (2 : Rat) * ((167 : Rat) / 500) ≤ 1; grind only
    · change ((33 : Rat) / 200) ≤ ((66 : Rat) / 125); grind only
    · grind only
    · change (1 : Rat) * ((61 : Rat) / 200) ≤ ((71 : Rat) / 125); grind only
    · grind only
    · change ((83 : Rat) / 250) ≤ 1 - (2 : Rat) * ((167 : Rat) / 500); grind only
    · change ((83 : Rat) / 250) ^ 691 ≤
        (((66 : Rat) / 125) - ((33 : Rat) / 200)) ^ 500 *
          (((71 : Rat) / 125) - (1 : Rat) * ((61 : Rat) / 200)) ^ 191
      have heq1 : ((66 : Rat) / 125) - ((33 : Rat) / 200) = ((363 : Rat) / 1000) := by grind only
      have heq2 : ((71 : Rat) / 125) - (1 : Rat) * ((61 : Rat) / 200) = ((263 : Rat) / 1000) := by
        grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 83 250 691 363 1000 500 263 1000 191
        (by decide) (by decide) (by decide) (by decide)
    · grind only
    · change ((1003 : Rat) / 500) ^ 500 ≤
        ((1058 : Rat) / 125) ^ 691 * (((33 : Rat) / 200) ^ 500 * (((61 : Rat) / 200) ^ 191) ^ 1)
      exact rat_pow_le_Bprime_of_nat 1003 500 500 1058 125 691 33 200 61 200 191 1
        (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Level `s = 3`: `(83/250, 1058/125) → (163/1000, 4413/100) = (0.163, 44.13)` via `r4_s3_cert`, `h = 6/25`:
  have hlvl3 : LevelAdmissible 4 3 ((163 : Rat) / 1000) ((4413 : Rat) / 100) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl2 r4_s3_cert
      (h := (6 : Rat) / 25) (T := (163 : Rat) / 1000) (B' := (4413 : Rat) / 100)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change (3 : Rat) * ((279 : Rat) / 1000) ≤ 1; grind only
    · change ((41 : Rat) / 250) ≤ ((83 : Rat) / 250); grind only
    · grind only
    · change (2 : Rat) * ((6 : Rat) / 25) ≤ ((617 : Rat) / 1000); grind only
    · grind only
    · change ((163 : Rat) / 1000) ≤ 1 - (3 : Rat) * ((279 : Rat) / 1000); grind only
    · change ((163 : Rat) / 1000) ^ 146 ≤
        (((83 : Rat) / 250) - ((41 : Rat) / 250)) ^ 125 *
          (((617 : Rat) / 1000) - (2 : Rat) * ((6 : Rat) / 25)) ^ 21
      have heq1 : ((83 : Rat) / 250) - ((41 : Rat) / 250) = ((21 : Rat) / 125) := by grind only
      have heq2 : ((617 : Rat) / 1000) - (2 : Rat) * ((6 : Rat) / 25) = ((137 : Rat) / 1000) := by
        grind only
      rw [heq1, heq2]
      exact rat_pow_le_mul_pow_of_nat 163 1000 146 21 125 125 137 1000 21
        (by decide) (by decide) (by decide) (by decide)
    · grind only
    · change ((1058 : Rat) / 125) ^ 125 ≤
        ((4413 : Rat) / 100) ^ 146 * (((41 : Rat) / 250) ^ 125 * (((6 : Rat) / 25) ^ 21) ^ 2)
      exact rat_pow_le_Bprime_of_nat 1058 125 125 4413 100 146 41 250 6 25 21 2
        (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Level `s = 4`: `(163/1000, 4413/100) → (0, 9969/40) = (0, 249.225)` via `r4_s4_cert`, `h = 21/100`:
  have hlvl4 : LevelAdmissible 4 4 0 ((9969 : Rat) / 40) := by
    refine theorem_6_3_level_step (by decide) (by decide) (by decide) hlvl3 r4_s4_cert
      (h := (21 : Rat) / 100) (T := 0) (B' := (9969 : Rat) / 40)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change (4 : Rat) * ((1 : Rat) / 4) ≤ 1; grind only
    · change ((163 : Rat) / 1000) ≤ ((163 : Rat) / 1000); exact Rat.le_refl
    · grind only
    · change (3 : Rat) * ((21 : Rat) / 100) ≤ ((63 : Rat) / 100); grind only
    · exact Rat.le_refl
    · change (0 : Rat) ≤ 1 - (4 : Rat) * ((1 : Rat) / 4); grind only
    · rw [rat_zero_pow (by decide : 1 ≤ r4_s4_cert.wn + r4_s4_cert.wd)]
      exact Rat.mul_nonneg
        (rat_pow_nonneg (by change 0 ≤ (163 : Rat) / 1000 - (163 : Rat) / 1000; grind only) _)
        (rat_pow_nonneg (by change 0 ≤ (63 : Rat) / 100 - (3 : Rat) * ((21 : Rat) / 100); grind only) _)
    · grind only
    · change ((4413 : Rat) / 100) ^ 1000 ≤
        ((9969 : Rat) / 40) ^ 1099 * (((163 : Rat) / 1000) ^ 1000 * (((21 : Rat) / 100) ^ 99) ^ 3)
      exact rat_pow_le_Bprime_of_nat 4413 100 1000 9969 40 1099 163 1000 21 100 99 3
        (by decide) (by decide) (by decide) (by decide) (by decide)
  exact diagonal_multicolor_of_level_r (num := 24923) (den := 100) (by decide) hlvl4 (by grind only)

/-- **Theorem 1.2 (`kim_liu_theorem_1_2`, Kim–Liu Section 1):**
    Combined statement of $R_3(k) \le 24.24^k$ and $R_4(k) \le 249.23^k$ for all sufficiently large $k$. -/
theorem kim_liu_theorem_1_2 :
    (∃ K₃ : Nat, 1 ≤ K₃ ∧
      ∀ (k N : Nat), K₃ ≤ k →
        100 ^ k * N ≥ 2424 ^ k →
        ∀ col : EdgeColoring 3 N, ∃ i : Fin 3, HasMonoClique col i k) ∧
    (∃ K₄ : Nat, 1 ≤ K₄ ∧
      ∀ (k N : Nat), K₄ ≤ k →
        100 ^ k * N ≥ 24923 ^ k →
        ∀ col : EdgeColoring 4 N, ∃ i : Fin 4, HasMonoClique col i k) :=
  ⟨kim_liu_theorem_1_2_three_colors_24_24, kim_liu_theorem_1_2_four_colors_249_23⟩

end KimLiuRamsey
