import KimLiuRamsey.ConvexRat

/-!
# KimLiuRamsey.GraphRamsey

Core finite graph, subset-mask, clique, bipartite red-density, balanced bipartition
(**Lemma 4.2**, `lemma_4_2_balanced_cut`), and two-color / multicolor Erdős–Szekeres
(**Equation (16)**, `erdos_szekeres_multicolor`) formalization in `Init`-only Lean 4.35.0
for Kim & Liu (`arXiv:2612.22375`).
-/

namespace KimLiuRamsey

/-! ## Section 1: Finite `Nat` Sums and Boolean Vertex Masks on `Fin N` -/

def sumFinNat : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinNat_congr {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i = g i) :
    sumFinNat N f = sumFinNat N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h _), h _]

theorem sumFinNat_add (N : Nat) (f g : Fin N → Nat) :
    sumFinNat N (fun i => f i + g i) = sumFinNat N f + sumFinNat N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat, ih]
    omega

theorem sumFinNat_const (N c : Nat) :
    sumFinNat N (fun _ => c) = N * c := by
  induction N with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat, ih, Nat.succ_mul]

theorem sumFinNat_mul_left (N c : Nat) (f : Fin N → Nat) :
    sumFinNat N (fun i => c * f i) = c * sumFinNat N f := by
  induction N with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat, ih, Nat.mul_add]

theorem sumFinNat_mul_right (N c : Nat) (f : Fin N → Nat) :
    sumFinNat N (fun i => f i * c) = sumFinNat N f * c := by
  induction N with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat, ih, Nat.add_mul]

theorem sumFinNat_le : ∀ {N : Nat} {f g : Fin N → Nat}, (∀ i, f i ≤ g i) → sumFinNat N f ≤ sumFinNat N g
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, f, g, h => by
    simp only [sumFinNat]
    have h1 := sumFinNat_le (f := fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (g := fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFinNat_swap (M N : Nat) (f : Fin M → Fin N → Nat) :
    sumFinNat M (fun i => sumFinNat N (fun j => f i j)) =
    sumFinNat N (fun j => sumFinNat M (fun i => f i j)) := by
  induction M with
  | zero =>
    simp only [sumFinNat]
    symm
    rw [sumFinNat_const, Nat.mul_zero]
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFinNat_add]

theorem sumFinNat_single (N : Nat) (i0 : Fin N) (c : Nat) :
    sumFinNat N (fun i => if i = i0 then c else 0) = c := by
  induction N with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [sumFinNat]
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi0
      have hz : sumFinNat k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
        have hc0 : ∀ i : Fin k,
            (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
          intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          simp [hne]
        rw [sumFinNat_congr hc0, sumFinNat_const, Nat.mul_zero]
      rw [hz]; simp
    · have hlt : i0.val < k := by omega
      let i0' : Fin k := ⟨i0.val, hlt⟩
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i0 := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
      simp only [hne_last, ↓reduceIte, Nat.add_zero]
      have hrew : sumFinNat k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = i0 then c else 0) =
          sumFinNat k (fun i : Fin k => if i = i0' then c else 0) := by
        apply sumFinNat_congr; intro i
        by_cases hi : i = i0'
        · subst hi
          have heq : (⟨i0'.val, Nat.lt_succ_of_lt i0'.isLt⟩ : Fin (k + 1)) = i0 := Fin.ext rfl
          simp [heq]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ i0 := by
            intro heq
            have hv : i.val = i0.val := congrArg Fin.val heq
            exact hi (Fin.ext hv)
          simp [hne, hi]
      rw [hrew, ih i0']

theorem sumFinNat_toRat (N : Nat) (f : Fin N → Nat) :
    ((sumFinNat N f : Nat) : Rat) = sumFinRat N (fun i => ((f i : Nat) : Rat)) := by
  induction N with
  | zero => simp [sumFinNat, sumFinRat]
  | succ k ih =>
    simp only [sumFinNat, sumFinRat, ← ih]
    exact_mod_cast rfl

theorem pigeonhole_nat_strict {N : Nat} {f g : Fin N → Nat}
    (hsum : sumFinNat N g < sumFinNat N f) :
    ∃ i : Fin N, g i < f i := by
  exact Classical.byContradiction fun hnot => by
    have hle : ∀ i : Fin N, f i ≤ g i := fun i =>
      Classical.byContradiction fun hi => hnot ⟨i, by omega⟩
    have := sumFinNat_le hle
    omega

/-! ### Boolean Masks (`S : Fin N → Bool`), Cardinality, and Canonical Embedding -/

def SubMask {N : Nat} (A B : Fin N → Bool) : Prop :=
  ∀ v : Fin N, A v = true → B v = true

def DisjointMask {N : Nat} (A B : Fin N → Bool) : Prop :=
  ∀ v : Fin N, A v = true → B v = false

def maskCard {N : Nat} (S : Fin N → Bool) : Nat :=
  sumFinNat N (fun v => if S v then 1 else 0)

theorem maskCard_full (N : Nat) : maskCard (fun _ : Fin N => true) = N := by
  unfold maskCard
  simp only [↓reduceIte, sumFinNat_const, Nat.mul_one]

theorem maskCard_le (N : Nat) (S : Fin N → Bool) : maskCard S ≤ N := by
  have h : maskCard S ≤ maskCard (fun _ : Fin N => true) := by
    unfold maskCard
    apply sumFinNat_le; intro v; cases S v <;> simp
  rw [maskCard_full] at h; exact h

theorem maskCard_compl {N : Nat} (S : Fin N → Bool) :
    maskCard S + maskCard (fun v => !S v) = N := by
  unfold maskCard
  rw [← sumFinNat_add]
  have h1 : (fun i : Fin N => (if S i = true then 1 else 0) + (if (!S i) = true then 1 else 0)) =
      (fun _ => 1) := by
    funext i; cases S i <;> rfl
  rw [h1, sumFinNat_const, Nat.mul_one]

theorem maskCard_pos_of_mem {N : Nat} {S : Fin N → Bool} {v : Fin N} (hv : S v = true) :
    1 ≤ maskCard S := by
  unfold maskCard
  have hle : sumFinNat N (fun u => if u = v then 1 else 0) ≤
      sumFinNat N (fun u => if S u then 1 else 0) := by
    apply sumFinNat_le; intro u
    by_cases huv : u = v
    · subst huv; simp [hv]
    · simp [huv]
  rw [sumFinNat_single] at hle
  exact hle

theorem maskCard_exists_mem {N : Nat} {S : Fin N → Bool} (hpos : 1 ≤ maskCard S) :
    ∃ v : Fin N, S v = true := by
  exact Classical.byContradiction fun hnot => by
    have h0 : ∀ v : Fin N, (if S v then 1 else 0) = 0 := by
      intro v
      cases hSv : S v
      · rfl
      · exfalso; exact hnot ⟨v, hSv⟩
    unfold maskCard at hpos
    rw [sumFinNat_congr h0, sumFinNat_const, Nat.mul_zero] at hpos
    omega

theorem maskCard_strict_lt {N : Nat} {A B : Fin N → Bool} (hsub : SubMask A B)
    {v : Fin N} (hBv : B v = true) (hAv : A v = false) :
    maskCard A < maskCard B := by
  have hplus : maskCard A + 1 ≤ maskCard B := by
    have h1 : maskCard A + sumFinNat N (fun u => if u = v then 1 else 0) ≤ maskCard B := by
      unfold maskCard
      rw [← sumFinNat_add]
      apply sumFinNat_le; intro u
      by_cases huv : u = v
      · subst huv; simp [hAv, hBv]
      · simp only [huv, ↓reduceIte, Nat.add_zero]
        cases hAu : A u
        · simp
        · simp [hsub u hAu]
    rw [sumFinNat_single] at h1
    exact h1
  omega

/-- Canonical order-preserving embedding `Fin (maskCard S) → Fin N` into `{v | S v = true}`. -/
def maskEmbed : {N : Nat} → (S : Fin N → Bool) → Fin (maskCard S) → Fin N
  | 0, _, i => Fin.elim0 i
  | k + 1, S, i =>
      let S_init : Fin k → Bool := fun j => S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      if hlt : i.val < maskCard S_init then
        let u := maskEmbed S_init ⟨i.val, hlt⟩
        ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
      else
        ⟨k, Nat.lt_succ_self k⟩

theorem maskCard_succ {k : Nat} (S : Fin (k + 1) → Bool) :
    maskCard S = maskCard (fun j : Fin k => S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
      (if S ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) := rfl

theorem maskEmbed_mem : ∀ {N : Nat} (S : Fin N → Bool) (i : Fin (maskCard S)),
    S (maskEmbed S i) = true
  | 0, _, i => Fin.elim0 i
  | k + 1, S, i => by
    have hcard := maskCard_succ S
    unfold maskEmbed
    dsimp only
    by_cases hlt : i.val < maskCard (fun j : Fin k => S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    · simp only [hlt, ↓reduceDIte]
      exact maskEmbed_mem (fun j : Fin k => S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩
    · simp only [hlt, ↓reduceDIte]
      have hi := Nat.lt_of_lt_of_eq i.isLt hcard
      cases hlast : S ⟨k, Nat.lt_succ_self k⟩
      · rw [hlast] at hi
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi
        omega
      · rfl

theorem maskEmbed_inj : ∀ {N : Nat} (S : Fin N → Bool) (i j : Fin (maskCard S)),
    maskEmbed S i = maskEmbed S j → i = j
  | 0, _, i, _, _ => Fin.elim0 i
  | k + 1, S, i, j, heq => by
    have hcard := maskCard_succ S
    unfold maskEmbed at heq
    dsimp only at heq
    by_cases hi : i.val < maskCard (fun u : Fin k => S ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) <;>
      by_cases hj : j.val < maskCard (fun u : Fin k => S ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩)
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hval : (maskEmbed (fun u : Fin k => S ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) ⟨i.val, hi⟩).val =
          (maskEmbed (fun u : Fin k => S ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) ⟨j.val, hj⟩).val :=
        congrArg (fun x => x.val) heq
      have hinj := maskEmbed_inj (fun u : Fin k => S ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩)
        ⟨i.val, hi⟩ ⟨j.val, hj⟩ (Fin.ext hval)
      have hij : i.val = j.val := congrArg (fun x => x.val) hinj
      exact Fin.ext hij
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hval : (maskEmbed (fun u : Fin k => S ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) ⟨i.val, hi⟩).val = k :=
        congrArg Fin.val heq
      have hlt := (maskEmbed (fun u : Fin k => S ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) ⟨i.val, hi⟩).isLt
      omega
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hval : k = (maskEmbed (fun u : Fin k => S ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) ⟨j.val, hj⟩).val :=
        congrArg Fin.val heq
      have hlt := (maskEmbed (fun u : Fin k => S ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) ⟨j.val, hj⟩).isLt
      omega
    · have hi_lt := Nat.lt_of_lt_of_eq i.isLt hcard
      have hj_lt := Nat.lt_of_lt_of_eq j.isLt hcard
      cases hlast : S ⟨k, Nat.lt_succ_self k⟩ <;>
        rw [hlast] at hi_lt hj_lt <;>
        simp only [↓reduceIte, Bool.false_eq_true] at hi_lt hj_lt
      · omega
      · apply Fin.ext; omega

/-! ## Section 2: `SimpleGraph`, `EdgeColoring`, Induced Subgraphs, and Cliques -/

structure SimpleGraph (N : Nat) where
  adj : Fin N → Fin N → Bool
  symm : ∀ u v : Fin N, adj u v = adj v u
  loopless : ∀ u : Fin N, adj u u = false

namespace SimpleGraph

def compl {N : Nat} (G : SimpleGraph N) : SimpleGraph N where
  adj u v := decide (u ≠ v) && !G.adj u v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [h, h', G.symm u v]
  loopless u := by simp

def induced {N : Nat} (G : SimpleGraph N) (S : Fin N → Bool) : SimpleGraph (maskCard S) where
  adj i j := G.adj (maskEmbed S i) (maskEmbed S j)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

end SimpleGraph

def HasCliqueIn {N : Nat} (G : SimpleGraph N) (S : Fin N → Bool) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin N,
    (∀ i : Fin k, S (f i) = true) ∧
    (∀ i j : Fin k, f i = f j → i = j) ∧
    (∀ i j : Fin k, i ≠ j → G.adj (f i) (f j) = true)

def HasClique {N : Nat} (G : SimpleGraph N) (k : Nat) : Prop :=
  HasCliqueIn G (fun _ => true) k

theorem hasCliqueIn_mono {N : Nat} {G : SimpleGraph N} {A B : Fin N → Bool} {k : Nat}
    (hsub : SubMask A B) (h : HasCliqueIn G A k) : HasCliqueIn G B k := by
  obtain ⟨f, hmem, hinj, hadj⟩ := h
  exact ⟨f, fun i => hsub (f i) (hmem i), hinj, hadj⟩

theorem hasClique_of_hasCliqueIn {N : Nat} {G : SimpleGraph N} {S : Fin N → Bool} {k : Nat}
    (h : HasCliqueIn G S k) : HasClique G k :=
  hasCliqueIn_mono (fun _ _ => rfl) h

theorem hasCliqueIn_zero {N : Nat} (G : SimpleGraph N) (S : Fin N → Bool) :
    HasCliqueIn G S 0 :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem hasCliqueIn_one {N : Nat} (G : SimpleGraph N) {S : Fin N → Bool} (hpos : 1 ≤ maskCard S) :
    HasCliqueIn G S 1 := by
  obtain ⟨v, hv⟩ := maskCard_exists_mem hpos
  refine ⟨fun _ => v, fun _ => hv, ?_, ?_⟩
  · intro i j _; apply Fin.ext; have := i.isLt; have := j.isLt; omega
  · intro i j hij; exfalso; apply hij; apply Fin.ext; have := i.isLt; have := j.isLt; omega

theorem hasCliqueIn_of_induced {N : Nat} (G : SimpleGraph N) (S : Fin N → Bool) {k : Nat}
    (h : HasClique (G.induced S) k) : HasCliqueIn G S k := by
  obtain ⟨f, _, hinj, hadj⟩ := h
  refine ⟨fun i => maskEmbed S (f i), fun i => maskEmbed_mem S (f i), ?_, ?_⟩
  · intro i j heq
    exact hinj i j (maskEmbed_inj S (f i) (f j) heq)
  · intro i j hij
    exact hadj i j hij

theorem hasCliqueIn_compl_induced {N : Nat} (G : SimpleGraph N) (S : Fin N → Bool) {k : Nat}
    (h : HasClique (G.induced S).compl k) : HasCliqueIn G.compl S k := by
  obtain ⟨f, _, hinj, hadj⟩ := h
  refine ⟨fun i => maskEmbed S (f i), fun i => maskEmbed_mem S (f i), ?_, ?_⟩
  · intro i j heq
    exact hinj i j (maskEmbed_inj S (f i) (f j) heq)
  · intro i j hij
    have h1 := hadj i j hij
    dsimp only [SimpleGraph.compl, SimpleGraph.induced] at h1 ⊢
    have hne : maskEmbed S (f i) ≠ maskEmbed S (f j) := fun heq =>
      hij (hinj i j (maskEmbed_inj S _ _ heq))
    simp at h1
    simp [hne, h1]

theorem hasCliqueIn_extend_pivot {N : Nat} {G : SimpleGraph N} {S S' : Fin N → Bool}
    (hsub : SubMask S' S) {v : Fin N} (hv : S v = true)
    (hjoin : ∀ u : Fin N, S' u = true → G.adj v u = true)
    {k : Nat} (hcl : HasCliqueIn G S' k) :
    HasCliqueIn G S (k + 1) := by
  obtain ⟨f, hmem, hinj, hadj⟩ := hcl
  let g : Fin (k + 1) → Fin N := fun i =>
    if h : i.val < k then f ⟨i.val, h⟩ else v
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i; dsimp only [g]
    by_cases h : i.val < k
    · simp only [h, ↓reduceDIte]; exact hsub _ (hmem _)
    · simp only [h, ↓reduceDIte]; exact hv
  · intro i j heq; dsimp only [g] at heq
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte] at heq
      have h' := hinj ⟨i.val, hi⟩ ⟨j.val, hj⟩ heq
      have hv : i.val = j.val := congrArg (fun x => x.val) h'
      exact Fin.ext hv
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hadj_v := hjoin (f ⟨i.val, hi⟩) (hmem _)
      rw [heq, G.loopless v] at hadj_v
      contradiction
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hadj_v := hjoin (f ⟨j.val, hj⟩) (hmem _)
      rw [← heq, G.loopless v] at hadj_v
      contradiction
    · apply Fin.ext; have := i.isLt; have := j.isLt; omega
  · intro i j hij; dsimp only [g]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      have hne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := fun h => by
        have hv : i.val = j.val := congrArg (fun x => x.val) h
        exact hij (Fin.ext hv)
      exact hadj _ _ hne
    · simp only [hi, hj, ↓reduceDIte]
      rw [G.symm]; exact hjoin _ (hmem _)
    · simp only [hi, hj, ↓reduceDIte]
      exact hjoin _ (hmem _)
    · exfalso; apply hij; apply Fin.ext; have := i.isLt; have := j.isLt; omega

/-- Gluing a red spine `K_{k0}` in `A` (all joined in red to `B`) with a red `K_{k1}` in `B`
    gives a red `K_{k0 + k1}` in `C`. -/
theorem hasCliqueIn_glue_book {N : Nat} {G : SimpleGraph N} {A B C : Fin N → Bool}
    (hAC : SubMask A C) (hBC : SubMask B C)
    (hjoin : ∀ u v : Fin N, A u = true → B v = true → G.adj u v = true)
    {k0 k1 : Nat} (hc0 : HasCliqueIn G A k0) (hc1 : HasCliqueIn G B k1) :
    HasCliqueIn G C (k0 + k1) := by
  obtain ⟨f0, hmem0, hinj0, hadj0⟩ := hc0
  obtain ⟨f1, hmem1, hinj1, hadj1⟩ := hc1
  let g : Fin (k0 + k1) → Fin N := fun i =>
    if h : i.val < k0 then f0 ⟨i.val, h⟩ else f1 ⟨i.val - k0, by omega⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i; dsimp only [g]
    by_cases h : i.val < k0
    · simp only [h, ↓reduceDIte]; exact hAC _ (hmem0 _)
    · simp only [h, ↓reduceDIte]; exact hBC _ (hmem1 _)
  · intro i j heq; dsimp only [g] at heq
    by_cases hi : i.val < k0 <;> by_cases hj : j.val < k0
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hidx := hinj0 _ _ heq
      have hv : i.val = j.val := congrArg (fun x => x.val) hidx
      exact Fin.ext hv
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hadj_cross := hjoin _ _ (hmem0 ⟨i.val, hi⟩) (hmem1 ⟨j.val - k0, by omega⟩)
      rw [heq, G.loopless] at hadj_cross
      contradiction
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hadj_cross := hjoin _ _ (hmem0 ⟨j.val, hj⟩) (hmem1 ⟨i.val - k0, by omega⟩)
      rw [← heq, G.loopless] at hadj_cross
      contradiction
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hidx := hinj1 _ _ heq
      have hv_eq : i.val - k0 = j.val - k0 := congrArg Fin.val hidx
      exact Fin.ext (by omega)
  · intro i j hij; dsimp only [g]
    by_cases hi : i.val < k0 <;> by_cases hj : j.val < k0
    · simp only [hi, hj, ↓reduceDIte]
      apply hadj0; intro h
      have hv : i.val = j.val := congrArg (fun x => x.val) h
      exact hij (Fin.ext hv)
    · simp only [hi, hj, ↓reduceDIte]
      exact hjoin _ _ (hmem0 _) (hmem1 _)
    · simp only [hi, hj, ↓reduceDIte]
      rw [G.symm]; exact hjoin _ _ (hmem0 _) (hmem1 _)
    · simp only [hi, hj, ↓reduceDIte]
      apply hadj1; intro h
      have hv : i.val - k0 = j.val - k0 := congrArg Fin.val h
      exact hij (Fin.ext (by omega))

/-! ### `r`-Colorings of `K_N` (`EdgeColoring r N`) -/

structure EdgeColoring (r N : Nat) where
  col : Fin N → Fin N → Fin r
  symm : ∀ u v : Fin N, col u v = col v u

def HasMonoCliqueIn {r N : Nat} (c : EdgeColoring r N) (S : Fin N → Bool)
    (color : Fin r) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin N,
    (∀ i : Fin k, S (f i) = true) ∧
    (∀ i j : Fin k, f i = f j → i = j) ∧
    (∀ i j : Fin k, i ≠ j → c.col (f i) (f j) = color)

def HasMonoClique {r N : Nat} (c : EdgeColoring r N) (color : Fin r) (k : Nat) : Prop :=
  HasMonoCliqueIn c (fun _ => true) color k

def inducedColoring {r N : Nat} (c : EdgeColoring r N) (S : Fin N → Bool) :
    EdgeColoring r (maskCard S) where
  col i j := c.col (maskEmbed S i) (maskEmbed S j)
  symm _ _ := c.symm _ _

/-- Red-letter edition graph of color `redCol` (Kim–Liu Section 1 & Section 6):
    edges of color `redCol` become Red; all other colors become Blue. -/
def colorGraph {r N : Nat} (c : EdgeColoring r N) (redCol : Fin r) : SimpleGraph N where
  adj u v := decide (u ≠ v) && decide (c.col u v = redCol)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [h, h', c.symm u v]
  loopless u := by simp

theorem hasMonoCliqueIn_iff_colorGraph {r N : Nat} (c : EdgeColoring r N)
    (S : Fin N → Bool) (redCol : Fin r) (k : Nat) :
    HasMonoCliqueIn c S redCol k ↔ HasCliqueIn (colorGraph c redCol) S k := by
  constructor
  · rintro ⟨f, hmem, hinj, hcol⟩
    refine ⟨f, hmem, hinj, ?_⟩
    intro i j hij
    unfold colorGraph; dsimp only
    have hne : f i ≠ f j := fun h => hij (hinj i j h)
    simp [hne, hcol i j hij]
  · rintro ⟨f, hmem, hinj, hadj⟩
    refine ⟨f, hmem, hinj, ?_⟩
    intro i j hij
    have h := hadj i j hij
    unfold colorGraph at h; dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

theorem hasMonoCliqueIn_of_induced {r N : Nat} (c : EdgeColoring r N)
    (S : Fin N → Bool) (color : Fin r) {k : Nat}
    (h : HasMonoClique (inducedColoring c S) color k) :
    HasMonoCliqueIn c S color k := by
  obtain ⟨f, _, hinj, hcol⟩ := h
  refine ⟨fun i => maskEmbed S (f i), fun i => maskEmbed_mem S (f i), ?_, ?_⟩
  · intro i j heq; exact hinj i j (maskEmbed_inj S _ _ heq)
  · intro i j hij; exact hcol i j hij

theorem hasMonoCliqueIn_extend_pivot {r N : Nat} {c : EdgeColoring r N}
    {S S' : Fin N → Bool} (hsub : SubMask S' S) {v : Fin N} (hv : S v = true)
    {color : Fin r}
    (hjoin : ∀ u : Fin N, S' u = true → u ≠ v ∧ c.col v u = color)
    {k : Nat} (hcl : HasMonoCliqueIn c S' color k) :
    HasMonoCliqueIn c S color (k + 1) := by
  rw [hasMonoCliqueIn_iff_colorGraph] at hcl ⊢
  apply hasCliqueIn_extend_pivot hsub hv _ hcl
  intro u hu
  obtain ⟨hne, hc⟩ := hjoin u hu
  unfold colorGraph; dsimp only
  have hne' : v ≠ u := fun h => hne h.symm
  simp [hne', hc]

theorem hasMonoClique_one {r N : Nat} (c : EdgeColoring r N) (color : Fin r) (hN : 1 ≤ N) :
    HasMonoClique c color 1 := by
  rw [HasMonoClique, hasMonoCliqueIn_iff_colorGraph]
  apply hasCliqueIn_one
  rw [maskCard_full]; exact hN

/-! ## Section 3: Red Edge Counts, Densities, and Lemma 4.2 (`lemma_4_2_balanced_cut`) -/

/-- Number of ordered red edges `(u, v)` in `G` (`2 * e_R(G)`). -/
def orderedRedEdges {N : Nat} (G : SimpleGraph N) : Nat :=
  sumFinNat N (fun u => sumFinNat N (fun v => if G.adj u v then 1 else 0))

/-- Red edges between disjoint `X` and `Y`. -/
def bipRedEdges {N : Nat} (G : SimpleGraph N) (X Y : Fin N → Bool) : Nat :=
  sumFinNat N (fun x => sumFinNat N (fun y => if X x && Y y && G.adj x y then 1 else 0))

/-- Bipartite red density `d_R(X, Y) = e_R(X, Y) / (|X| * |Y|)` over `Rat`. -/
def bipRedDensity {N : Nat} (G : SimpleGraph N) (X Y : Fin N → Bool) : Rat :=
  ((bipRedEdges G X Y : Nat) : Rat) / (((maskCard X * maskCard Y : Nat) : Rat))

/-- Graph red density `d_R(G) = orderedRedEdges(G) / (N * (N - 1))` over `Rat`. -/
def graphRedDensity {N : Nat} (G : SimpleGraph N) : Rat :=
  ((orderedRedEdges G : Nat) : Rat) / (((N * (N - 1) : Nat) : Rat))

/-! ### Pascal's Triangle Absorption & Double-Counting Proof of Lemma 4.2 -/

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, a + 1 => binom n a + binom n (a + 1)

theorem binom_gt {n a : Nat} (h : n < a) : binom n a = 0 := by
  induction n generalizing a with
  | zero =>
    cases a with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    cases a with
    | zero => omega
    | succ k =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih, binom_gt (Nat.lt_succ_self m), Nat.add_zero]

theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih]
    cases m <;> simp [binom] <;> omega

theorem binom_pos {n a : Nat} (ha : a ≤ n) : 1 ≤ binom n a := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst this; decide
  | succ m ih =>
    cases a with
    | zero => simp [binom]
    | succ k =>
      simp only [binom]
      have := ih (a := k) (by omega)
      omega

theorem binom_absorb_left (n a : Nat) :
    (a + 1) * binom (n + 1) (a + 1) = (n + 1) * binom n a := by
  induction n generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ k => simp [binom]
  | succ m ih =>
    cases a with
    | zero =>
      rw [Nat.zero_add, Nat.one_mul, binom_one]
      have hb0 : binom (m + 1) 0 = 1 := rfl
      rw [hb0, Nat.mul_one]
    | succ k =>
      change (k + 2) * (binom (m + 1) (k + 1) + binom (m + 1) (k + 2)) =
        (m + 2) * (binom m k + binom m (k + 1))
      have ih1 := ih k
      have ih2 := ih (k + 1)
      have hsplit : (k + 2) * binom (m + 1) (k + 1) =
          (k + 1) * binom (m + 1) (k + 1) + binom (m + 1) (k + 1) := by
        have : k + 2 = (k + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have hm2 : ∀ x, (m + 2) * x = (m + 1) * x + x := fun x => Nat.succ_mul (m + 1) x
      rw [Nat.mul_add, hsplit, ih1, ih2]
      simp only [binom]
      rw [Nat.mul_add, hm2 (binom m k), hm2 (binom m (k + 1))]
      omega

theorem binom_absorb_right {n a : Nat} (ha : a ≤ n + 1) :
    (n + 1 - a) * binom (n + 1) a = (n + 1) * binom n a := by
  induction n generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0; simp [binom]
  | succ m ih =>
    cases a with
    | zero => simp [binom]
    | succ k =>
      by_cases htop : k = m + 1
      · subst htop
        rw [Nat.sub_self, Nat.zero_mul, binom_gt (Nat.lt_succ_self (m + 1)), Nat.mul_zero]
      · have hk_le : k ≤ m := by omega
        have hsub0 : m + 1 + 1 - (k + 1) = m + 1 - k := by omega
        rw [hsub0]
        have hbin : binom (m + 2) (k + 1) = binom (m + 1) k + binom (m + 1) (k + 1) := rfl
        have hbin_m : binom (m + 1) (k + 1) = binom m k + binom m (k + 1) := rfl
        rw [hbin]
        have ih1 := ih (a := k) (by omega)
        have ih2 := ih (a := k + 1) (by omega)
        have hsub : m + 1 - k = (m + 1 - (k + 1)) + 1 := by omega
        have hmul2 : (m + 1 - k) * binom (m + 1) (k + 1) =
            (m + 1 - (k + 1)) * binom (m + 1) (k + 1) + binom (m + 1) (k + 1) := by
          conv => lhs; rw [hsub]
          rw [Nat.add_mul, Nat.one_mul]
        have hm2 : ∀ x, (m + 2) * x = (m + 1) * x + x := fun x => Nat.succ_mul (m + 1) x
        rw [Nat.mul_add, ih1, hmul2, ih2, hbin_m, Nat.mul_add, hm2 (binom m k), hm2 (binom m (k + 1))]
        omega

theorem binom_absorb_pair {n a : Nat} (hn : 2 ≤ n) (ha1 : 1 ≤ a) (ha2 : a < n) :
    n * (n - 1) * binom (n - 2) (a - 1) = a * (n - a) * binom n a := by
  let m := n - 2
  let k := a - 1
  have hn_eq : n = m + 2 := by omega
  have ha_eq : a = k + 1 := by omega
  have hk_le : k ≤ m := by omega
  have hna : n - a = m + 1 - k := by omega
  have hnm1 : n - 1 = m + 1 := by omega
  have hnm2 : n - 2 = m := rfl
  have ham1 : a - 1 = k := rfl
  rw [hnm2, ham1, hnm1, hna, hn_eq, ha_eq]
  have h1 := binom_absorb_left (m + 1) k
  have h2 := binom_absorb_right (n := m) (a := k) (by omega)
  calc (m + 2) * (m + 1) * binom m k
      = (m + 2) * ((m + 1) * binom m k) := by rw [Nat.mul_assoc]
    _ = (m + 2) * ((m + 1 - k) * binom (m + 1) k) := by rw [← h2]
    _ = (m + 1 - k) * ((m + 2) * binom (m + 1) k) := by ac_rfl
    _ = (m + 1 - k) * ((k + 1) * binom (m + 2) (k + 1)) := by rw [← h1]
    _ = (k + 1) * (m + 1 - k) * binom (m + 2) (k + 1) := by ac_rfl

/-- Cut score of `X : Fin n → Bool` under quadratic pair weights `W` and linear bonuses `bX, bY`. -/
def cutScore {n : Nat} (W : Fin n → Fin n → Nat) (bX bY : Fin n → Nat) (X : Fin n → Bool) : Nat :=
  sumFinNat n (fun u => sumFinNat n (fun v => if X u && !X v then W u v else 0)) +
  sumFinNat n (fun u => if X u then bX u else bY u)

/-- Recursive sum of `cutScore W bX bY X` over all `binom n a` masks `X` of cardinality `a`. -/
def sumCutScore : (n a : Nat) → (Fin n → Fin n → Nat) → (Fin n → Nat) → (Fin n → Nat) → Nat
  | 0, 0, _, _, _ => 0
  | 0, _ + 1, _, _, _ => 0
  | n + 1, 0, W, _, bY =>
      let W' : Fin n → Fin n → Nat := fun u v => W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      let bX' : Fin n → Nat := fun u => bY ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ -- unused at `a = 0`
      let bY' : Fin n → Nat := fun u => bY ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
      sumCutScore n 0 W' bX' bY' + bY ⟨n, Nat.lt_succ_self n⟩
  | n + 1, a + 1, W, bX, bY =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let W' : Fin n → Fin n → Nat := fun u v =>
        W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      -- Branch `X last = true` (`a` elements in `0..n-1`):
      let bX_in : Fin n → Nat := fun u => bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
      let bY_in : Fin n → Nat := fun v =>
        bY ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ + W last ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      -- Branch `X last = false` (`a + 1` elements in `0..n-1`):
      let bX_out : Fin n → Nat := fun u =>
        bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ + W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last
      let bY_out : Fin n → Nat := fun v => bY ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      (sumCutScore n a W' bX_in bY_in + binom n a * bX last) +
      (if a + 1 ≤ n then sumCutScore n (a + 1) W' bX_out bY_out + binom n (a + 1) * bY last else 0)

theorem cutScore_extend {n : Nat} (W : Fin (n + 1) → Fin (n + 1) → Nat)
    (hloop : W ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ = 0)
    (bX bY : Fin (n + 1) → Nat) (X' : Fin n → Bool) (lastBit : Bool) :
    let X : Fin (n + 1) → Bool := fun i =>
      if h : i.val < n then X' ⟨i.val, h⟩ else lastBit
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let W' : Fin n → Fin n → Nat := fun u v =>
      W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    cutScore W bX bY X =
      if lastBit then
        cutScore W'
          (fun u => bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩)
          (fun v => bY ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ + W last ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)
          X' + bX last
      else
        cutScore W'
          (fun u => bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ + W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last)
          (fun v => bY ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)
          X' + bY last := by
  intro X last W'
  have hXn : X ⟨n, Nat.lt_succ_self n⟩ = lastBit := by dsimp only [X]; simp
  have hXi : ∀ u : Fin n, X ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ = X' u := by
    intro u; dsimp only [X]; simp [u.isLt]
  unfold cutScore
  simp only [sumFinNat, hXn]
  -- Simplify inner sums
  have hrow : ∀ u : Fin n,
      (if X ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ && !lastBit then W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last else 0) =
      (if X' u && !lastBit then W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last else 0) := by
    intro u; rw [hXi u]
  have hcol : ∀ v : Fin n,
      (if lastBit && !X ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ then W last ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ else 0) =
      (if lastBit && !X' v then W last ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ else 0) := by
    intro v; rw [hXi v]
  have hmat : ∀ u : Fin n,
      sumFinNat n (fun v : Fin n =>
        if X ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ && !X ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ then
          W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ else 0) =
      sumFinNat n (fun v : Fin n => if X' u && !X' v then W' u v else 0) := by
    intro u; apply sumFinNat_congr; intro v; rw [hXi u, hXi v]
  have hlin : sumFinNat n (fun u : Fin n =>
      if X ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ then bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
      else bY ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) =
      sumFinNat n (fun u : Fin n =>
        if X' u then bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
        else bY ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) := by
    apply sumFinNat_congr; intro u; rw [hXi u]
  rw [sumFinNat_add, sumFinNat_congr hmat, sumFinNat_congr hrow, sumFinNat_congr hcol, hlin, hloop]
  cases lastBit
  · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_true, Bool.false_and, ↓reduceIte,
      Nat.add_zero]
    have hzero : sumFinNat n (fun _ : Fin n => 0) = 0 := by rw [sumFinNat_const, Nat.mul_zero]
    rw [hzero, Nat.add_zero]
    have hmerge : sumFinNat n (fun u : Fin n => if X' u then W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last else 0) +
        sumFinNat n (fun u : Fin n =>
          if X' u then bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ else bY ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) =
        sumFinNat n (fun u : Fin n =>
          if X' u then bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ + W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last
          else bY ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) := by
      rw [← sumFinNat_add]; apply sumFinNat_congr; intro u; cases X' u <;> simp <;> omega
    dsimp only [last] at *
    omega
  · simp only [Bool.false_eq_true, Bool.not_true, Bool.and_false, Bool.true_and, ↓reduceIte,
      Nat.add_zero]
    have hzero : sumFinNat n (fun _ : Fin n => 0) = 0 := by rw [sumFinNat_const, Nat.mul_zero]
    rw [hzero]
    have hmerge : sumFinNat n (fun v : Fin n => if !X' v then W last ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ else 0) +
        sumFinNat n (fun u : Fin n =>
          if X' u then bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ else bY ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) =
        sumFinNat n (fun v : Fin n =>
          if X' v then bX ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
          else bY ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ + W last ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) := by
      rw [← sumFinNat_add]; apply sumFinNat_congr; intro v; cases X' v <;> simp <;> omega
    dsimp only [last] at *
    omega

/-- Existence of a mask `X` of exact cardinality `a` achieving at least the Pascal average `sumCutScore`. -/
theorem exists_mask_ge_sumCutScore :
    ∀ (n a : Nat) (_ : a ≤ n) (W : Fin n → Fin n → Nat)
      (_ : ∀ u : Fin n, W u u = 0) (bX bY : Fin n → Nat),
      ∃ X : Fin n → Bool, maskCard X = a ∧ binom n a * cutScore W bX bY X ≥ sumCutScore n a W bX bY
  | 0, 0, _, _, _, _, _ =>
    ⟨fun i => Fin.elim0 i, rfl, by simp [binom, cutScore, sumCutScore, sumFinNat]⟩
  | 0, _ + 1, ha, _, _, _, _ => by omega
  | n + 1, 0, _, W, hloop, bX, bY => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let W' : Fin n → Fin n → Nat := fun u v =>
      W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    let bY' : Fin n → Nat := fun u => bY ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
    obtain ⟨X', hcard', hsc'⟩ := exists_mask_ge_sumCutScore n 0 (Nat.zero_le n) W'
      (fun u => hloop _) bY' bY'
    let X : Fin (n + 1) → Bool := fun i =>
      if h : i.val < n then X' ⟨i.val, h⟩ else false
    refine ⟨X, ?_, ?_⟩
    · unfold maskCard; simp only [sumFinNat]
      have h1 : sumFinNat n (fun v : Fin n => if X ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ then 1 else 0) =
          maskCard X' := by
        unfold maskCard; apply sumFinNat_congr; intro v; dsimp only [X]; simp [v.isLt]
      have h2 : X ⟨n, Nat.lt_succ_self n⟩ = false := by dsimp only [X]; simp
      rw [h1, hcard', h2]; simp
    · have hb0 : binom n 0 = 1 := by cases n <;> rfl
      rw [hb0, Nat.one_mul] at hsc'
      simp only [binom, Nat.one_mul, sumCutScore] at hsc' ⊢
      have hext : cutScore W bX bY X =
          cutScore W'
            (fun u => bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ + W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last)
            bY' X' + bY last := by
        have h := cutScore_extend W (hloop last) bX bY X' false
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact h
      have hX'false : ∀ u : Fin n, X' u = false := by
        intro u
        cases hXu : X' u
        · rfl
        · have := maskCard_pos_of_mem hXu; omega
      have hEq_bX : cutScore W'
          (fun u => bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ + W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last)
          bY' X' = cutScore W' bY' bY' X' := by
        unfold cutScore
        congr 1
        apply sumFinNat_congr; intro u; rw [hX'false u]; simp
      rw [hext, hEq_bX]
      dsimp only [W', bY', last] at hsc' ⊢
      omega
  | n + 1, a + 1, ha, W, hloop, bX, bY => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let W' : Fin n → Fin n → Nat := fun u v =>
      W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    let bX_in : Fin n → Nat := fun u => bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
    let bY_in : Fin n → Nat := fun v =>
      bY ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ + W last ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    obtain ⟨X_in, hcard_in, hsc_in⟩ := exists_mask_ge_sumCutScore n a (by omega) W'
      (fun u => hloop _) bX_in bY_in
    let X1 : Fin (n + 1) → Bool := fun i =>
      if h : i.val < n then X_in ⟨i.val, h⟩ else true
    have hcard1 : maskCard X1 = a + 1 := by
      unfold maskCard; simp only [sumFinNat]
      have h1 : sumFinNat n (fun v : Fin n => if X1 ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ then 1 else 0) =
          maskCard X_in := by
        unfold maskCard; apply sumFinNat_congr; intro v; dsimp only [X1]; simp [v.isLt]
      have h2 : X1 ⟨n, Nat.lt_succ_self n⟩ = true := by dsimp only [X1]; simp
      rw [h1, hcard_in, h2]; simp
    have hext1 : cutScore W bX bY X1 = cutScore W' bX_in bY_in X_in + bX last := by
      have h := cutScore_extend W (hloop last) bX bY X_in true
      simp only [↓reduceIte] at h
      exact h
    by_cases hlt : a + 1 ≤ n
    · let bX_out : Fin n → Nat := fun u =>
        bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ + W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last
      let bY_out : Fin n → Nat := fun v => bY ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      obtain ⟨X_out, hcard_out, hsc_out⟩ := exists_mask_ge_sumCutScore n (a + 1) hlt W'
        (fun u => hloop _) bX_out bY_out
      let X2 : Fin (n + 1) → Bool := fun i =>
        if h : i.val < n then X_out ⟨i.val, h⟩ else false
      have hcard2 : maskCard X2 = a + 1 := by
        unfold maskCard; simp only [sumFinNat]
        have h1 : sumFinNat n (fun v : Fin n => if X2 ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ then 1 else 0) =
            maskCard X_out := by
          unfold maskCard; apply sumFinNat_congr; intro v; dsimp only [X2]; simp [v.isLt]
        have h2 : X2 ⟨n, Nat.lt_succ_self n⟩ = false := by dsimp only [X2]; simp
        rw [h1, hcard_out, h2]; simp
      have hext2 : cutScore W bX bY X2 = cutScore W' bX_out bY_out X_out + bY last := by
        have h := cutScore_extend W (hloop last) bX bY X_out false
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact h
      by_cases hcmp : cutScore W bX bY X2 ≤ cutScore W bX bY X1
      · refine ⟨X1, hcard1, ?_⟩
        simp only [binom, sumCutScore, hlt, ↓reduceIte]
        rw [Nat.add_mul]
        have h1 : binom n a * cutScore W bX bY X1 ≥ sumCutScore n a W' bX_in bY_in + binom n a * bX last := by
          rw [hext1, Nat.mul_add]; omega
        have h2 : binom n (a + 1) * cutScore W bX bY X1 ≥
            sumCutScore n (a + 1) W' bX_out bY_out + binom n (a + 1) * bY last := by
          have hm : binom n (a + 1) * cutScore W bX bY X2 ≤ binom n (a + 1) * cutScore W bX bY X1 :=
            Nat.mul_le_mul_left _ hcmp
          rw [hext2, Nat.mul_add] at hm; omega
        dsimp only [W', bX_in, bY_in, bX_out, bY_out, last] at h1 h2 ⊢
        omega
      · refine ⟨X2, hcard2, ?_⟩
        have hcmp' : cutScore W bX bY X1 ≤ cutScore W bX bY X2 := by omega
        simp only [binom, sumCutScore, hlt, ↓reduceIte]
        rw [Nat.add_mul]
        have h1 : binom n a * cutScore W bX bY X2 ≥ sumCutScore n a W' bX_in bY_in + binom n a * bX last := by
          have hm : binom n a * cutScore W bX bY X1 ≤ binom n a * cutScore W bX bY X2 :=
            Nat.mul_le_mul_left _ hcmp'
          rw [hext1, Nat.mul_add] at hm; omega
        have h2 : binom n (a + 1) * cutScore W bX bY X2 ≥
            sumCutScore n (a + 1) W' bX_out bY_out + binom n (a + 1) * bY last := by
          rw [hext2, Nat.mul_add]; omega
        dsimp only [W', bX_in, bY_in, bX_out, bY_out, last] at h1 h2 ⊢
        omega
    · have heq : a = n := by omega
      subst heq
      refine ⟨X1, hcard1, ?_⟩
      simp only [binom, binom_gt (Nat.lt_succ_self a), Nat.add_zero, sumCutScore, hlt, ↓reduceIte]
      rw [hext1, Nat.mul_add]
      dsimp only [W', bX_in, bY_in, last] at hsc_in ⊢
      omega

/-- Closed-form Pascal double-counting identity for `n * (n - 1) * sumCutScore n a W bX bY`. -/
theorem sumCutScore_closed_form :
    ∀ (n a : Nat) (_ : a ≤ n) (W : Fin n → Fin n → Nat)
      (_ : ∀ u : Fin n, W u u = 0) (bX bY : Fin n → Nat),
      n * (n - 1) * sumCutScore n a W bX bY =
        binom n a * (a * (n - a) * sumFinNat n (fun u => sumFinNat n (fun v => W u v)) +
          (n - 1) * a * sumFinNat n bX +
          (n - 1) * (n - a) * sumFinNat n bY)
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, ha, _, _, _, _ => by omega
  | 1, 0, _, _, _, _, _ => by simp
  | 1, 1, _, _, _, _, _ => by simp
  | 1, _ + 2, ha, _, _, _, _ => by omega
  | m + 2, 0, _, W, hloop, bX, bY => by
    let n := m + 1
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let W' : Fin n → Fin n → Nat := fun u v =>
      W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    let bY' : Fin n → Nat := fun u => bY ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
    have ih := sumCutScore_closed_form n 0 (Nat.zero_le n) W' (fun u => hloop _) bY' bY'
    -- Notice at `a = 0`, `sumCutScore k 0 _ _ bY = sumFinNat k bY`!
    have h0_val : ∀ (k : Nat) (Wk : Fin k → Fin k → Nat) (x y : Fin k → Nat),
        sumCutScore k 0 Wk x y = sumFinNat k y := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k' ihk =>
        intro Wk x y
        simp only [sumCutScore, sumFinNat]
        rw [ihk]
    rw [h0_val (m + 2) W bX bY]
    simp only [binom, Nat.zero_mul, Nat.mul_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_add]
    ac_rfl
  | m + 2, k + 1, ha, W, hloop, bX, bY => by
    let n := m + 1
    have hn1 : 1 ≤ n := by omega
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let W' : Fin n → Fin n → Nat := fun u v =>
      W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    let bX_in : Fin n → Nat := fun u => bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
    let bY_in : Fin n → Nat := fun v =>
      bY ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ + W last ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    let bX_out : Fin n → Nat := fun u =>
      bX ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ + W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last
    let bY_out : Fin n → Nat := fun v => bY ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩

    -- Decompose `∑_{u,v < n+1} W`, `∑_{u < n+1} bX`, `∑_{u < n+1} bY` into `0..n-1` and `last`:
    let SW' := sumFinNat n (fun u => sumFinNat n (fun v => W' u v))
    let rowLast := sumFinNat n (fun v => W last ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)
    let colLast := sumFinNat n (fun u => W ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ last)
    let SbX' := sumFinNat n bX_in
    let SbY' := sumFinNat n bY_out

    have hSW_split : sumFinNat (n + 1) (fun u => sumFinNat (n + 1) (fun v => W u v)) =
        SW' + rowLast + colLast := by
      simp only [sumFinNat]
      rw [sumFinNat_add, hloop last]
      dsimp only [SW', rowLast, colLast, W', last]
      omega
    have hbX_split : sumFinNat (n + 1) bX = SbX' + bX last := rfl
    have hbY_split : sumFinNat (n + 1) bY = SbY' + bY last := rfl
    have hbY_in_sum : sumFinNat n bY_in = SbY' + rowLast := sumFinNat_add n bY_out _
    have hbX_out_sum : sumFinNat n bX_out = SbX' + colLast := sumFinNat_add n bX_in _

    -- Multiply `ih` by `(n + 1)` when `m ≥ 1` (`n ≥ 2`), or handle `m = 0` (`n = 1`, `k = 0`) directly!
    cases m with
    | zero =>
      -- `n + 1 = 2`, `k + 1 ≤ 2`: only `k = 0` (`a = 1`) or `k = 1` (`a = 2`):
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · -- `n = 2, a = 1`: direct unfold on 2 elements!
        have h00 := hloop ⟨0, by decide⟩
        have h11 := hloop ⟨1, by decide⟩
        dsimp only [SW', rowLast, colLast, SbX', SbY', W', bX_in, bY_in, bX_out, bY_out, last, n] at *
        simp only [sumCutScore, binom, sumFinNat, Nat.reduceLeDiff, ↓reduceIte]
        rw [h00, h11]; omega
      · -- `n = 2, a = 2`:
        have h00 := hloop ⟨0, by decide⟩
        have h11 := hloop ⟨1, by decide⟩
        dsimp only [SW', rowLast, colLast, SbX', SbY', W', bX_in, bY_in, bX_out, bY_out, last, n] at *
        simp only [sumCutScore, binom, sumFinNat, Nat.reduceLeDiff, ↓reduceIte]
        rw [h00, h11]; omega
    | succ m' =>
      -- Here `n = m' + 2 ≥ 2`, so `n - 1 = m' + 1 ≥ 1` never truncates!
      have hn_ge2 : 2 ≤ n := by omega
      have hsub_n1 : (n + 1) - 1 = n := by omega
      change (n + 1) * ((n + 1) - 1) * sumCutScore (n + 1) (k + 1) W bX bY = _
      rw [hsub_n1, hSW_split, hbX_split, hbY_split]
      have ih_in := sumCutScore_closed_form n k (by omega) W' (fun u => hloop _) bX_in bY_in
      rw [hbY_in_sum] at ih_in
      apply Nat.eq_of_mul_eq_mul_left (n := n - 1) (by omega)
      -- Now `(n - 1) * ((n + 1) * n * X) = (n + 1) * (n * (n - 1) * X)` so `ih_in` and `ih_out` substitute DIRECTLY!!
      have habs_L := binom_absorb_left n k
      -- `(k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k`
      have habs_R := binom_absorb_right (n := n) (a := k + 1) (by omega)
      -- `(n + 1 - (k + 1)) * binom (n + 1) (k + 1) = (n + 1) * binom n (k + 1)`

      by_cases hlt : k + 1 ≤ n
      · have ih_out := sumCutScore_closed_form n (k + 1) hlt W' (fun u => hloop _) bX_out bY_out
        rw [hbX_out_sum] at ih_out
        simp only [sumCutScore, hlt, ↓reduceIte]
        have hlhs_rew :
            (n - 1) * ((n + 1) * n *
              ((sumCutScore n k W' bX_in bY_in + binom n k * bX last) +
               (sumCutScore n (k + 1) W' bX_out bY_out + binom n (k + 1) * bY last))) =
            (n + 1) * (n * (n - 1) * sumCutScore n k W' bX_in bY_in) +
            (n - 1) * n * ((n + 1) * binom n k) * bX last +
            (n + 1) * (n * (n - 1) * sumCutScore n (k + 1) W' bX_out bY_out) +
            (n - 1) * n * ((n + 1) * binom n (k + 1)) * bY last := by
          simp only [Nat.mul_add]
          ac_rfl
        rw [hlhs_rew, ih_in, ih_out, ← habs_L, ← habs_R]
        -- Also express `(n + 1) * binom n k * (k * (n - k))` and `(n + 1) * binom n (k + 1) * ((k + 1) * (n - (k + 1)))`!
        -- Notice:
        -- 1) `(n + 1) * binom n k = (k + 1) * binom (n + 1) (k + 1)` (`habs_L`)
        -- 2) `(n + 1) * binom n (k + 1) = (n - k) * binom (n + 1) (k + 1)` (`habs_R`, since `n + 1 - (k + 1) = n - k`!)
        have hsub_nk : n + 1 - (k + 1) = n - k := by omega
        -- Substitute `(n + 1) * binom n k` and `(n + 1) * binom n (k + 1)` everywhere!
        let B := binom (n + 1) (k + 1)
        have hB1 : (n + 1) * binom n k = (k + 1) * B := habs_L.symm
        have hB2 : (n + 1) * binom n (k + 1) = (n - k) * B := by
          rw [hsub_nk] at habs_R; exact habs_R.symm
        -- Factor `(n + 1) * (binom n k * X) = ((n + 1) * binom n k) * X`:
        have hf1 : ∀ X : Nat, (n + 1) * (binom n k * X) = ((k + 1) * B) * X := by
          intro X; rw [← Nat.mul_assoc, hB1]
        have hf2 : ∀ X : Nat, (n + 1) * (binom n (k + 1) * X) = ((n - k) * B) * X := by
          intro X; rw [← Nat.mul_assoc, hB2]
        rw [hf1, hf2, hsub_nk]
        -- Now EVERY SINGLE TERM on BOTH sides is a polynomial multiple of `B`!
        -- Check the coefficients of `SW'`, `rowLast`, `colLast`, `SbX'`, `bX last`, `SbY'`, `bY last`:
        -- Coeff of `SW'` on LHS: `(k + 1) * k * (n - k) + (n - k) * (k + 1) * (n - (k + 1))`
        --   `= (k + 1) * (n - k) * (k + (n - (k + 1))) = (k + 1) * (n - k) * (n - 1)` == RHS!!
        -- Coeff of `rowLast` on LHS: `(k + 1) * (n - 1) * (n - k)` == RHS!!
        -- Coeff of `colLast` on LHS: `(n - k) * (n - 1) * (k + 1)` == RHS!!
        -- Coeff of `SbX'` on LHS: `(k + 1) * (n - 1) * k + (n - k) * (n - 1) * (k + 1)`
        --   `= (n - 1) * (k + 1) * (k + (n - k)) = (n - 1) * (k + 1) * n` == RHS!!
        -- Coeff of `SbY'` on LHS: `(k + 1) * (n - 1) * (n - k) + (n - k) * (n - 1) * (n - (k + 1))`
        --   `= (n - 1) * (n - k) * ((k + 1) + (n - (k + 1))) = (n - 1) * (n - k) * n` == RHS!!
        have h_ident1 : k + (n - (k + 1)) = n - 1 := by omega
        have h_ident2 : k + (n - k) = n := by omega
        have h_ident3 : (k + 1) + (n - (k + 1)) = n := by omega
        -- Check by casting to `Int` where `grind` solves polynomial identities instantaneously!
        apply Int.ofNat.inj
        push_cast
        have hi1 : (k : Int) + ((n - (k + 1) : Nat) : Int) = ((n - 1 : Nat) : Int) := by exact_mod_cast h_ident1
        have hi2 : (k : Int) + ((n - k : Nat) : Int) = (n : Int) := by exact_mod_cast h_ident2
        have hi3 : ((k + 1 : Nat) : Int) + ((n - (k + 1) : Nat) : Int) = (n : Int) := by exact_mod_cast h_ident3
        have hi4 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by exact_mod_cast rfl
        grind only
      · -- Case `k + 1 = n + 1`, i.e., `k = n`:
        have hkn : k = n := by omega
        subst hkn
        change (n - 1) * ((n + 1) * n * sumCutScore (n + 1) (n + 1) W bX bY) =
          (n - 1) * (binom (n + 1) (n + 1) *
            ((n + 1) * ((n + 1) - (n + 1)) * (SW' + rowLast + colLast) +
             n * (n + 1) * (SbX' + bX last) +
             n * ((n + 1) - (n + 1)) * (SbY' + bY last)))
        simp only [sumCutScore, hlt, ↓reduceIte, Nat.add_zero, Nat.sub_self, Nat.mul_zero,
          Nat.zero_mul, Nat.zero_add, binom_self, Nat.one_mul]
        have hlhs_rew :
            (n - 1) * ((n + 1) * n * (sumCutScore n n W' bX_in bY_in + bX last)) =
            (n + 1) * (n * (n - 1) * sumCutScore n n W' bX_in bY_in) +
            (n - 1) * (n + 1) * n * bX last := by
          apply Int.ofNat.inj; push_cast; grind only
        rw [hlhs_rew, ih_in]
        dsimp only [SbX']
        simp only [binom_self, Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero,
          Nat.zero_add, Nat.one_mul]
        apply Int.ofNat.inj; push_cast; grind only

/-- **Lemma 4.2 (`lemma_4_2_balanced_cut`, Kim–Liu Section 4.1):**
    For every `N ≥ 2`, `p : Rat`, and 2-coloring `G : SimpleGraph N` with `graphRedDensity G ≥ p`,
    there is a partition `(X, Y)` (`Y v = !X v`) with `3 * |X| ≥ N`, `3 * |Y| ≥ N`,
    `1 ≤ |X|`, `1 ≤ |Y|`, and `bipRedDensity G X Y ≥ p`. -/
theorem lemma_4_2_balanced_cut {N : Nat} (hN : 2 ≤ N) (G : SimpleGraph N) {p : Rat}
    (hdens : p ≤ graphRedDensity G) :
    ∃ X Y : Fin N → Bool,
      DisjointMask X Y ∧
      (∀ v : Fin N, X v = true ∨ Y v = true) ∧
      1 ≤ maskCard X ∧ 1 ≤ maskCard Y ∧
      N ≤ 3 * maskCard X ∧ N ≤ 3 * maskCard Y ∧
      p ≤ bipRedDensity G X Y := by
  let a := N / 2
  have ha_le : a ≤ N := by omega
  have ha_pos : 1 ≤ a := by omega
  have hNa_pos : 1 ≤ N - a := by omega
  have h3a : N ≤ 3 * a := by omega
  have h3Na : N ≤ 3 * (N - a) := by omega
  let W : Fin N → Fin N → Nat := fun u v => if G.adj u v then 1 else 0
  have hloop : ∀ u : Fin N, W u u = 0 := fun u => by dsimp only [W]; simp [G.loopless u]
  obtain ⟨X, hcardX, hsc⟩ := exists_mask_ge_sumCutScore N a ha_le W hloop (fun _ => 0) (fun _ => 0)
  let Y : Fin N → Bool := fun v => !X v
  have hcardY : maskCard Y = N - a := by
    have hc := maskCard_compl X
    dsimp only [Y]; omega
  have hclosed := sumCutScore_closed_form N a ha_le W hloop (fun _ => 0) (fun _ => 0)
  have hz0 : sumFinNat N (fun _ => 0) = 0 := by rw [sumFinNat_const, Nat.mul_zero]
  simp only [hz0, Nat.mul_zero, Nat.add_zero] at hclosed
  -- Notice `cutScore W 0 0 X = bipRedEdges G X Y` and `∑_{u,v} W u v = orderedRedEdges G`!
  have hcut_eq : cutScore W (fun _ => 0) (fun _ => 0) X = bipRedEdges G X Y := by
    unfold cutScore bipRedEdges
    have hlin0 : sumFinNat N (fun u : Fin N => if X u then 0 else 0) = 0 := by
      have : (fun u : Fin N => if X u then 0 else 0) = fun _ => 0 := by funext u; split <;> rfl
      rw [this, hz0]
    rw [hlin0, Nat.add_zero]
    apply sumFinNat_congr; intro u; apply sumFinNat_congr; intro v
    dsimp only [W, Y]
    by_cases hXu : X u <;> by_cases hXv : X v <;> by_cases hadj : G.adj u v <;>
      simp [hXu, hXv, hadj]
  rw [hcut_eq] at hsc
  have hbin_pos : 1 ≤ binom N a := binom_pos ha_le
  -- Multiply `hsc` by `N * (N - 1)` and cancel `binom N a ≥ 1`:
  have hmul_N : binom N a * (N * (N - 1) * bipRedEdges G X Y) ≥
      binom N a * (a * (N - a) * orderedRedEdges G) := by
    have hm := Nat.mul_le_mul_left (N * (N - 1)) hsc
    have h1 : N * (N - 1) * (binom N a * bipRedEdges G X Y) =
        binom N a * (N * (N - 1) * bipRedEdges G X Y) := by ac_rfl
    rw [h1, hclosed] at hm
    exact hm
  have hnat_dens : a * (N - a) * orderedRedEdges G ≤ N * (N - 1) * bipRedEdges G X Y :=
    Nat.le_of_mul_le_mul_left hmul_N (by omega)
  -- Convert `hnat_dens` to `graphRedDensity G ≤ bipRedDensity G X Y` in `Rat`:
  have hrat_dens : graphRedDensity G ≤ bipRedDensity G X Y := by
    unfold graphRedDensity bipRedDensity
    rw [hcardX, hcardY]
    have hNN1_pos : (0 : Rat) < ((N * (N - 1) : Nat) : Rat) := by
      have : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have haNa_pos : (0 : Rat) < ((a * (N - a) : Nat) : Rat) := by
      have : 0 < a * (N - a) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    rw [rat_div_le_iff hNN1_pos]
    apply rat_le_of_mul_le_mul_right haNa_pos
    have haNa_ne : ((a * (N - a) : Nat) : Rat) ≠ 0 := by grind only
    have hEq0 := rat_div_mul_cancel (a := ((bipRedEdges G X Y : Nat) : Rat)) haNa_ne
    have hEq : ((((bipRedEdges G X Y : Nat) : Rat) / ((a * (N - a) : Nat) : Rat)) *
        ((N * (N - 1) : Nat) : Rat)) * ((a * (N - a) : Nat) : Rat) =
        ((N * (N - 1) : Nat) : Rat) * ((bipRedEdges G X Y : Nat) : Rat) := by
      grind only
    rw [hEq]
    have hcast : ((a * (N - a) : Nat) : Rat) * ((orderedRedEdges G : Nat) : Rat) ≤
        ((N * (N - 1) : Nat) : Rat) * ((bipRedEdges G X Y : Nat) : Rat) := by
      exact_mod_cast hnat_dens
    have hcomm : ((orderedRedEdges G : Nat) : Rat) * ((a * (N - a) : Nat) : Rat) =
        ((a * (N - a) : Nat) : Rat) * ((orderedRedEdges G : Nat) : Rat) := by grind only
    rw [hcomm]; exact hcast
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_, ?_, Rat.le_trans hdens hrat_dens⟩
  · intro v hv; dsimp only [Y]; simp [hv]
  · intro v; dsimp only [Y]; cases X v <;> simp
  · rw [hcardX]; exact ha_pos
  · rw [hcardY]; exact hNa_pos
  · rw [hcardX]; exact h3a
  · rw [hcardY]; exact h3Na

/-! ## Section 4: Multicolor & Two-Color Erdős–Szekeres Theorem (Kim–Liu Eq. (16)) -/

/-- Decidable check whether some coordinate of `b : Fin r → Nat` is `0`. -/
def hasZeroCoord {r : Nat} (b : Fin r → Nat) : Bool :=
  decide (∃ i : Fin r, b i = 0)

/-- Exact multinomial Erdős–Szekeres bound with fuel `fuel ≥ ∑_i b_i`. -/
def esMultinom (r : Nat) : Nat → (Fin r → Nat) → Nat
  | 0, _ => 1
  | fuel + 1, b =>
      if hasZeroCoord b then 1
      else sumFinNat r (fun i => esMultinom r fuel (fun j => if j = i then b j - 1 else b j))

theorem esMultinom_pos {r : Nat} (hr : 1 ≤ r) :
    ∀ (fuel : Nat) (b : Fin r → Nat), 1 ≤ esMultinom r fuel b
  | 0, _ => Nat.le_refl 1
  | fuel + 1, b => by
    unfold esMultinom
    by_cases hz : hasZeroCoord b
    · simp [hz]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      let i0 : Fin r := ⟨0, by omega⟩
      have hsingle : sumFinNat r (fun i => if i = i0 then 1 else 0) ≤
          sumFinNat r (fun i => esMultinom r fuel (fun j => if j = i then b j - 1 else b j)) := by
        apply sumFinNat_le; intro i
        by_cases hi : i = i0
        · subst hi; simp [esMultinom_pos hr fuel _]
        · simp [hi]
      rw [sumFinNat_single] at hsingle
      exact hsingle

theorem sum_decr_coord {r : Nat} (b : Fin r → Nat) (i : Fin r) (hbi : 1 ≤ b i) :
    sumFinNat r (fun j => if j = i then b j - 1 else b j) + 1 = sumFinNat r b := by
  have h1 : sumFinNat r (fun j => if j = i then b j - 1 else b j) +
      sumFinNat r (fun j => if j = i then 1 else 0) = sumFinNat r b := by
    rw [← sumFinNat_add]
    apply sumFinNat_congr; intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  rw [sumFinNat_single] at h1
  exact h1

/-- Combinatorial Ramsey property of `esMultinom`: for `r ≥ 2`, `a_i ≥ 1`, and
    `N ≥ esMultinom r fuel (fun i => a_i - 1)`, every `r`-coloring of `K_N` has a monochromatic `K_{a_i}`. -/
theorem esMultinom_ramsey {r : Nat} (hr : 2 ≤ r) :
    ∀ (fuel : Nat) (a : Fin r → Nat) (_ : ∀ i, 1 ≤ a i)
      (_ : sumFinNat r (fun i => a i - 1) ≤ fuel)
      {N : Nat} (_ : esMultinom r fuel (fun i => a i - 1) ≤ N)
      (c : EdgeColoring r N),
      ∃ i : Fin r, HasMonoClique c i (a i)
  | 0, a, ha, hfuel, N, hN, c => by
    let i0 : Fin r := ⟨0, by omega⟩
    have hai0 : a i0 - 1 ≤ sumFinNat r (fun i => a i - 1) := by
      have hs : sumFinNat r (fun i => if i = i0 then a i0 - 1 else 0) ≤
          sumFinNat r (fun i => a i - 1) := by
        apply sumFinNat_le; intro i; by_cases hi : i = i0 <;> simp [hi]
      rw [sumFinNat_single] at hs; exact hs
    have ha1 : a i0 = 1 := by
      have h1 := ha i0
      have h2 := Nat.le_trans hai0 hfuel
      omega
    have hN1 : 1 ≤ N := by
      change esMultinom r 0 _ ≤ N at hN
      unfold esMultinom at hN
      exact hN
    exact ⟨i0, ha1 ▸ hasMonoClique_one c i0 hN1⟩
  | fuel + 1, a, ha, hfuel, N, hN, c => by
    let b : Fin r → Nat := fun i => a i - 1
    change esMultinom r (fuel + 1) b ≤ N at hN
    change sumFinNat r b ≤ fuel + 1 at hfuel
    unfold esMultinom at hN
    by_cases hz : hasZeroCoord b
    · simp only [hz, ↓reduceIte] at hN
      unfold hasZeroCoord at hz
      simp only [decide_eq_true_eq] at hz
      obtain ⟨i0, hi0⟩ := hz
      have ha1 : a i0 = 1 := by have := ha i0; dsimp only [b] at hi0; omega
      exact ⟨i0, ha1 ▸ hasMonoClique_one c i0 hN⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hN
      have hall_pos : ∀ i : Fin r, 1 ≤ b i := by
        intro i
        unfold hasZeroCoord at hz; simp only [decide_eq_true_eq] at hz
        exact Classical.byContradiction fun h0 => hz ⟨i, by omega⟩
      have hsum_ge_r : r ≤ sumFinNat r (fun i => esMultinom r fuel (fun j => if j = i then b j - 1 else b j)) := by
        have hle1 : sumFinNat r (fun _ => 1) ≤
            sumFinNat r (fun i => esMultinom r fuel (fun j => if j = i then b j - 1 else b j)) :=
          sumFinNat_le (fun _ => esMultinom_pos (by omega) fuel _)
        rw [sumFinNat_const, Nat.mul_one] at hle1; exact hle1
      have hN_ge2 : 2 ≤ N := by omega
      let v0 : Fin N := ⟨0, by omega⟩
      let S_col : Fin r → Fin N → Bool := fun i u => decide (u ≠ v0) && decide (c.col v0 u = i)
      have hpart : sumFinNat r (fun i => maskCard (S_col i)) = N - 1 := by
        unfold maskCard
        rw [sumFinNat_swap]
        have hinner : ∀ u : Fin N,
            sumFinNat r (fun i => if S_col i u then 1 else 0) = if u = v0 then 0 else 1 := by
          intro u
          by_cases huv : u = v0
          · rw [huv]
            have h0 : (fun i : Fin r => if S_col i v0 then 1 else 0) = fun _ => 0 := by
              funext i; dsimp only [S_col]; simp
            rw [h0, sumFinNat_const, Nat.mul_zero]; simp
          · simp only [huv, ↓reduceIte]
            have hrew : (fun i : Fin r => if S_col i u then 1 else 0) =
                (fun i : Fin r => if i = c.col v0 u then 1 else 0) := by
              funext i; dsimp only [S_col]
              by_cases hc : c.col v0 u = i
              · subst hc; simp [huv]
              · have hc' : i ≠ c.col v0 u := fun h => hc h.symm
                simp [huv, hc, hc']
            rw [hrew, sumFinNat_single]
        rw [sumFinNat_congr hinner]
        have htot : sumFinNat N (fun u => (if u = v0 then 0 else 1) + (if u = v0 then 1 else 0)) = N := by
          have : (fun u : Fin N => (if u = v0 then 0 else 1) + (if u = v0 then 1 else 0)) = fun _ => 1 := by
            funext u; by_cases h : u = v0 <;> simp [h]
          rw [this, sumFinNat_const, Nat.mul_one]
        rw [sumFinNat_add, sumFinNat_single] at htot
        omega
      let es_i : Fin r → Nat := fun i => esMultinom r fuel (fun j => if j = i then b j - 1 else b j)
      change sumFinNat r es_i ≤ N at hN
      have hes_pos : ∀ i, 1 ≤ es_i i := fun _ => esMultinom_pos (by omega) fuel _
      have hsum_sub : sumFinNat r (fun i => es_i i - 1) + r = sumFinNat r es_i := by
        have h1 : sumFinNat r (fun i => (es_i i - 1) + 1) = sumFinNat r es_i := by
          apply sumFinNat_congr; intro i; have := hes_pos i; omega
        rw [sumFinNat_add, sumFinNat_const, Nat.mul_one] at h1; exact h1
      have hstrict : sumFinNat r (fun i => es_i i - 1) < sumFinNat r (fun i => maskCard (S_col i)) := by
        rw [hpart]; omega
      obtain ⟨i_win, hwin⟩ := pigeonhole_nat_strict hstrict
      have hcard_ge : es_i i_win ≤ maskCard (S_col i_win) := by omega
      let a' : Fin r → Nat := fun j => if j = i_win then a j - 1 else a j
      have ha'1 : ∀ j, 1 ≤ a' j := by
        intro j; dsimp only [a']
        by_cases hj : j = i_win
        · subst hj; simp only [↓reduceIte]; have := hall_pos j; dsimp only [b] at this; omega
        · simp only [hj, ↓reduceIte]; exact ha j
      have hb'_eq : (fun j => a' j - 1) = (fun j => if j = i_win then b j - 1 else b j) := by
        funext j; dsimp only [a', b]; by_cases hj : j = i_win <;> simp [hj]
      have hfuel' : sumFinNat r (fun j => a' j - 1) ≤ fuel := by
        rw [hb'_eq]
        have hdec := sum_decr_coord b i_win (hall_pos i_win)
        omega
      have hcard_ge' : esMultinom r fuel (fun j => a' j - 1) ≤ maskCard (S_col i_win) := by
        rw [hb'_eq]; exact hcard_ge
      obtain ⟨col_found, hcl_ind⟩ := esMultinom_ramsey hr fuel a' ha'1 hfuel' hcard_ge'
        (inducedColoring c (S_col i_win))
      have hcl_in := hasMonoCliqueIn_of_induced c (S_col i_win) col_found hcl_ind
      by_cases hsame : col_found = i_win
      · subst hsame
        have hai_eq : a' col_found + 1 = a col_found := by
          dsimp only [a']; simp only [↓reduceIte]
          have := hall_pos col_found; dsimp only [b] at this; omega
        have hext := hasMonoCliqueIn_extend_pivot (S := fun _ => true) (S' := S_col col_found)
          (fun _ _ => rfl) (v := v0) rfl
          (fun u hu => by
            dsimp only [S_col] at hu
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
            exact hu)
          hcl_in
        rw [hai_eq] at hext
        exact ⟨col_found, hext⟩
      · have hai_eq : a' col_found = a col_found := by
          dsimp only [a']; simp [hsame]
        rw [hai_eq] at hcl_in
        exact ⟨col_found, hasMonoCliqueIn_iff_colorGraph c _ _ _ |>.mpr
          (hasClique_of_hasCliqueIn ((hasMonoCliqueIn_iff_colorGraph c _ _ _).mp hcl_in))⟩

/-- Multinomial real/rational upper bound: if `L : Fin r → Rat` has `L_i > 0` and `∑_i L_i ≤ 1`,
    then `(esMultinom r fuel b : Rat) * ∏_i L_i ^ (b_i) ≤ 1`. -/
theorem esMultinom_mul_prod_le_one {r : Nat} (hr : 1 ≤ r) :
    ∀ (fuel : Nat) (b : Fin r → Nat) {L : Fin r → Rat}
      (_ : ∀ i, 0 < L i) (_ : sumFinRat r L ≤ 1),
      ((esMultinom r fuel b : Nat) : Rat) * prodFinRat r (fun i => L i ^ b i) ≤ 1
  | 0, b, L, hL_pos, hL_sum => by
    unfold esMultinom
    have hL_le1 : ∀ i : Fin r, L i ≤ 1 := by
      intro i
      have hs : sumFinRat r (fun j => if j = i then L i else 0) ≤ sumFinRat r L := by
        apply sumFinRat_le; intro j
        by_cases hj : j = i
        · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
        · simp only [hj, ↓reduceIte]; have _ := hL_pos j; grind only
      rw [sumFinRat_single] at hs
      have _ := hL_sum
      grind only
    have hprod_le1 : ∀ (k : Nat) (f : Fin k → Rat), (∀ j, 0 ≤ f j ∧ f j ≤ 1) → prodFinRat k f ≤ 1 := by
      intro k
      induction k with
      | zero => intros; simp [prodFinRat]
      | succ k' ih =>
        intro f hf
        simp only [prodFinRat]
        have h1 := ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun j => hf _)
        have h2 := hf ⟨k', Nat.lt_succ_self k'⟩
        have hm := rat_mul_le_mul h1 h2.2
          (prodFinRat_nonneg (fun j => (hf _).1)) (by decide)
        grind only
    have hp := hprod_le1 r (fun i => L i ^ b i) (fun i =>
      ⟨rat_pow_nonneg (by have := hL_pos i; grind only) _,
       rat_pow_le_one (by have := hL_pos i; grind only) (hL_le1 i) _⟩)
    have hc1 : ((1 : Nat) : Rat) = 1 := by exact_mod_cast rfl
    rw [hc1]; grind only
  | fuel + 1, b, L, hL_pos, hL_sum => by
    unfold esMultinom
    have hL_le1 : ∀ i : Fin r, L i ≤ 1 := by
      intro i
      have hs : sumFinRat r (fun j => if j = i then L i else 0) ≤ sumFinRat r L := by
        apply sumFinRat_le; intro j
        by_cases hj : j = i
        · subst hj; simp only [↓reduceIte]; exact Rat.le_refl
        · simp only [hj, ↓reduceIte]; have := hL_pos j; grind only
      rw [sumFinRat_single] at hs
      grind only
    by_cases hz : hasZeroCoord b
    · simp only [hz, ↓reduceIte]
      exact esMultinom_mul_prod_le_one hr 0 b hL_pos hL_sum
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hall_pos : ∀ i : Fin r, 1 ≤ b i := by
        intro i
        unfold hasZeroCoord at hz; simp only [decide_eq_true_eq] at hz
        exact Classical.byContradiction fun h0 => hz ⟨i, by omega⟩
      rw [sumFinNat_toRat, ← sumFinRat_mul_right]
      -- Factor `∏_j L_j^(b_j) = L_i * ∏_j L_j^((b - e_i)_j)` for each `i`:
      have hfactor : ∀ i : Fin r,
          prodFinRat r (fun j => L j ^ b j) =
            L i * prodFinRat r (fun j => L j ^ (if j = i then b j - 1 else b j)) := by
        intro i
        have hgen : ∀ (k : Nat) (hk : k ≤ r),
            prodFinRat k (fun j : Fin k => L ⟨j.val, by omega⟩ ^ b ⟨j.val, by omega⟩) =
              (if i.val < k then L i else 1) *
              prodFinRat k (fun j : Fin k =>
                L ⟨j.val, by omega⟩ ^ (if (⟨j.val, by omega⟩ : Fin r) = i then b ⟨j.val, by omega⟩ - 1 else b ⟨j.val, by omega⟩)) := by
          intro k
          induction k with
          | zero => intro _; simp [prodFinRat]
          | succ k' ih =>
            intro hk
            simp only [prodFinRat]
            rw [ih (by omega)]
            by_cases heq : (⟨k', hk⟩ : Fin r) = i
            · subst heq
              have hnot : ¬ (k' < k') := Nat.lt_irrefl k'
              have hlt : k' < k' + 1 := Nat.lt_succ_self k'
              simp only [hnot, hlt, ↓reduceIte]
              have hb1 : b ⟨k', hk⟩ = (b ⟨k', hk⟩ - 1) + 1 := by
                have := hall_pos ⟨k', hk⟩; omega
              have hpow : L ⟨k', hk⟩ ^ b ⟨k', hk⟩ = L ⟨k', hk⟩ ^ (b ⟨k', hk⟩ - 1) * L ⟨k', hk⟩ := by
                conv => lhs; rw [hb1]
                rw [Rat.pow_succ]
              rw [hpow]; grind only
            · have hi_iff : (i.val < k' + 1) ↔ (i.val < k') := by
                have hne_val : i.val ≠ k' := fun hv => heq (Fin.ext hv.symm)
                omega
              by_cases hilt : i.val < k'
              · have hilt1 : i.val < k' + 1 := by omega
                simp only [hilt, hilt1, heq, ↓reduceIte]; grind only
              · have hilt1 : ¬ (i.val < k' + 1) := by omega
                simp only [hilt, hilt1, heq, ↓reduceIte]; grind only
        have hfull := hgen r (Nat.le_refl r)
        simp only [i.isLt, ↓reduceIte] at hfull
        have hlhs : (fun j : Fin r => L ⟨j.val, j.isLt⟩ ^ b ⟨j.val, j.isLt⟩) = (fun j => L j ^ b j) := by
          funext j; rfl
        have hrhs : (fun j : Fin r =>
            L ⟨j.val, j.isLt⟩ ^ (if (⟨j.val, j.isLt⟩ : Fin r) = i then b ⟨j.val, j.isLt⟩ - 1 else b ⟨j.val, j.isLt⟩)) =
            (fun j => L j ^ (if j = i then b j - 1 else b j)) := by
          funext j; rfl
        rw [hlhs, hrhs] at hfull
        exact hfull
      have hterm_le : ∀ i : Fin r,
          ((esMultinom r fuel (fun j => if j = i then b j - 1 else b j) : Nat) : Rat) *
            prodFinRat r (fun j => L j ^ b j) ≤ L i := by
        intro i
        rw [hfactor i]
        have ih := esMultinom_mul_prod_le_one hr fuel (fun j => if j = i then b j - 1 else b j) hL_pos hL_sum
        have hm := rat_mul_le_mul_left ih (by have := hL_pos i; grind only : 0 ≤ L i)
        grind only
      exact Rat.le_trans (sumFinRat_le hterm_le) hL_sum

/-- **Multicolor Erdős–Szekeres Bound (`erdos_szekeres_multicolor`, Kim–Liu Eq. (16)):**
    For `r ≥ 2`, `a_1, ..., a_r ≥ 1`, and `L_1, ..., L_r > 0` with `∑_i L_i ≤ 1`,
    if `(N : Rat) * ∏_i L_i ^ (a_i - 1) ≥ 1` (and a fortiori if `(N : Rat) * ∏_i L_i ^ a_i ≥ 1`),
    then every `r`-coloring of `K_N` contains a monochromatic `K_{a_i}` for some `i : Fin r`. -/
theorem erdos_szekeres_multicolor {r N : Nat} (hr : 2 ≤ r)
    (a : Fin r → Nat) (ha : ∀ i, 1 ≤ a i)
    (L : Fin r → Rat) (hL_pos : ∀ i, 0 < L i) (hL_sum : sumFinRat r L ≤ 1)
    (hN_bound : 1 ≤ (N : Rat) * prodFinRat r (fun i => L i ^ (a i - 1))) :
    ∀ c : EdgeColoring r N, ∃ i : Fin r, HasMonoClique c i (a i) := by
  intro c
  let b : Fin r → Nat := fun i => a i - 1
  let fuel := sumFinNat r b
  have hes_ub := esMultinom_mul_prod_le_one (by omega) fuel b hL_pos hL_sum
  have hprod_pos : 0 < prodFinRat r (fun i => L i ^ b i) := by
    have hgen : ∀ (k : Nat) (g : Fin k → Rat), (∀ j, 0 < g j) → 0 < prodFinRat k g := by
      intro k
      induction k with
      | zero => intros; simp only [prodFinRat]; grind only
      | succ k' ih =>
        intro g hg; simp only [prodFinRat]
        exact Rat.mul_pos (ih _ (fun j => hg _)) (hg _)
    exact hgen r _ (fun i => rat_pow_pos (hL_pos i) _)
  have hle_rat : ((esMultinom r fuel b : Nat) : Rat) ≤ (N : Rat) :=
    rat_le_of_mul_le_mul_right hprod_pos (Rat.le_trans hes_ub hN_bound)
  have hle_nat : esMultinom r fuel b ≤ N := by exact_mod_cast hle_rat
  exact esMultinom_ramsey hr fuel a ha (Nat.le_refl fuel) hle_nat c

/-- **Two-Color Erdős–Szekeres Bound (`erdos_szekeres_two_color`, Kim–Liu Section 4.1):**
    For `0 < λ < 1`, `i, j ≥ 1`, and `(N : Rat) * λ^i * (1 - λ)^j ≥ 1`,
    every `G : SimpleGraph N` contains a red `K_i` (`HasClique G i`) or a blue `K_j` (`HasClique G.compl j`). -/
theorem erdos_szekeres_two_color {N i j : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {lam : Rat} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hN_bound : 1 ≤ (N : Rat) * (lam ^ i * (1 - lam) ^ j))
    (G : SimpleGraph N) :
    HasClique G i ∨ HasClique G.compl j := by
  let c : EdgeColoring 2 N :=
    { col := fun u v => if G.adj u v then ⟨0, by decide⟩ else ⟨1, by decide⟩
      symm := fun u v => by rw [G.symm u v] }
  let a : Fin 2 → Nat := fun t => if t.val = 0 then i else j
  let L : Fin 2 → Rat := fun t => if t.val = 0 then lam else 1 - lam
  have ha : ∀ t : Fin 2, 1 ≤ a t := fun t => by dsimp only [a]; split <;> assumption
  have hL_pos : ∀ t : Fin 2, 0 < L t := fun t => by
    dsimp only [L]
    by_cases ht : t.val = 0
    · simp [ht, hlam0]
    · simp only [ht, ↓reduceIte]; grind only
  have hL_sum : sumFinRat 2 L ≤ 1 := by
    simp only [sumFinRat, L]; grind only
  have hprod_le : lam ^ i * (1 - lam) ^ j ≤ prodFinRat 2 (fun t => L t ^ (a t - 1)) := by
    simp only [prodFinRat, Rat.one_mul, L, a]
    have hi_le : lam ^ i ≤ lam ^ (i - 1) :=
      rat_pow_anti_exp (by grind only) (by grind only) (by omega)
    have hj_le : (1 - lam) ^ j ≤ (1 - lam) ^ (j - 1) :=
      rat_pow_anti_exp (by grind only) (by grind only) (by omega)
    exact rat_mul_le_mul hi_le hj_le
      (rat_pow_nonneg (by grind only) i)
      (rat_pow_nonneg (by grind only) (j - 1))
  have hN_es : 1 ≤ (N : Rat) * prodFinRat 2 (fun t => L t ^ (a t - 1)) := by
    have hm := rat_mul_le_mul_left hprod_le (by exact_mod_cast Nat.zero_le N : (0 : Rat) ≤ (N : Rat))
    grind only
  obtain ⟨col_idx, hmono⟩ := erdos_szekeres_multicolor (by decide) a ha L hL_pos hL_sum hN_es c
  by_cases hc0 : col_idx.val = 0
  · left
    have hci : a col_idx = i := by dsimp only [a]; simp [hc0]
    rw [hci] at hmono
    obtain ⟨f, _, hinj, hcol⟩ := hmono
    refine ⟨f, fun _ => rfl, hinj, ?_⟩
    intro u v huv
    have h1 := hcol u v huv
    dsimp only [c] at h1
    cases hadj : G.adj (f u) (f v)
    · rw [hadj] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hv := congrArg Fin.val h1; dsimp only at hv; omega
    · rfl
  · right
    have hc1 : col_idx.val = 1 := by have := col_idx.isLt; omega
    have hcj : a col_idx = j := by dsimp only [a]; simp [hc0]
    rw [hcj] at hmono
    obtain ⟨f, _, hinj, hcol⟩ := hmono
    refine ⟨f, fun _ => rfl, hinj, ?_⟩
    intro u v huv
    have h1 := hcol u v huv
    dsimp only [c] at h1
    have hne : f u ≠ f v := fun h => huv (hinj u v h)
    unfold SimpleGraph.compl; dsimp only
    cases hadj : G.adj (f u) (f v)
    · simp [hne]
    · rw [hadj] at h1; simp only [↓reduceIte] at h1
      have hv := congrArg Fin.val h1; dsimp only at hv; omega

end KimLiuRamsey
