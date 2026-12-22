import KimLiuRamsey.WeightedDescent

/-!
# KimLiuRamsey.SharpnessAndBarriers

Pure-kernel (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms)
formal resolutions of the theoretical open problems in Section 8 (*Concluding remarks*,
lines 984–989) of Jaehoon Kim and Hong Liu, *"Reading books with weights improves Ramsey upper
bounds"* (`arXiv:2612.22375`, Dec 14, 2026):

1. **Section 1 — Open Problem 2 (Kim–Liu line 988, Claim 5.1 Sharpness Under Row Re-Optimization):**
   - `row_reoptimization_exact_invariance`: On any finite graph whose $(X_B, Y_R)$ and
     $(X_B, Y \setminus Y_R)$ blocks are row-regular, for **every** 2-block page profile $v'$ on
     $Y_R \sqcup (Y \setminus Y_R)$ and **every** arbitrary re-optimized row profile $u'$ on $X_B$,
     $\Xi(X_B, Y, u', v') \le \Xi(X_B, Y, \mathbf{1}_{X_B}, v') \le \Xi(X_B, Y, \mathbf{1}_{X_B}, v_{\mathrm{opt}})$,
     answering Kim & Liu's row-weight re-optimization question in the **negative** (identically zero gain).
   - `exists_sharp_two_block_graph`: Explicit constructive finite loopless symmetric `SimpleGraph N`
     (modular circulant blocks + explicit pivot vertex $v_0$) realizing arbitrary rational block sizes
     and rational $2 \times 2$ block densities with exact row- and column-biregularity.

2. **Section 2 — Open Problem 1 (Kim–Liu line 986, Large-$r$ Asymptotics & $r \ge 5$ Phase Transition of Theorem 6.3):**
   - `IsBelowKappa` and `kappaCert_isBelowKappa`: Exact root-free rational predicate for
     $\lambda < \kappa(p, \mu, wn/wd)$ satisfied by every `KappaCert` (all 50 certificates).
   - `theorem_6_3_final_step_r_pow_r_barrier`: Exact final-step barrier
     $(B_r / r^r)^{wn + wd} > (B_{r-1} / r^{r-1})^{wd}$ for every fixed positive weight $w = wn / wd > 0$.
   - `kappa_small_weight_sqrt_loss`: Quantitative $\Theta(\sqrt{w})$ small-weight drop in $\lambda / p$.
   - `theorem_6_3_iterated_infimum_le_r_pow_r` & `theorem_6_3_r5_approaches_3125`: For **every**
     $r \ge 2$ (including $r = 5$, $5^5 = 3125$) and **every** rational $\varepsilon > 0$, iterating
     Theorem 6.3 $r$ times from $(1, 1)$ with vanishing weights $w_1 = \dots = w_r = 1 / W \to 0^+$
     achieves `Theorem63IteratedBase r r 0 B_r` and `LevelAdmissible r r 0 B_r` with
     $B_r \le ((1 + \varepsilon) r)^r$, proving $\inf B_r \le r^r$ for all $r \ge 2$.

3. **Section 3 — Open Problem 3b (Kim–Liu line 984, Lu–Wang-Type Universal Lower Barriers for Iterated Weighted Descents):**
   - `weighted_book_hyperbola_lower_barrier`: Every admissible pair $(\sigma, \tau)$ derivable by
     arbitrary finite trees of Erdős–Szekeres, symmetry, monotonicity, cone interpolation, and
     Weighted-Book Corollary 4.3 + Lemma 4.6 (`IsBelowKappa`) with iterated off-diagonal page reuse
     satisfies the sharp self-consistent hyperbola $(2 - \sigma)(2 - \tau) \ge 2$
     ($\sigma + \tau - \frac{1}{2}\sigma\tau \le 1$), forcing $4 B_{\mathrm{pair}}^2 - 12 B_{\mathrm{pair}} + 1 \ge 0$
     ($B_{\mathrm{pair}} > \frac{2914}{1000} = 2.914$) and $B_{\mathrm{cor43}} > \frac{14}{5} = 2.80$.
   - `multi_stage_descent_circle_lower_barrier`: Enlarging the derivation system with arbitrary
     $K$-stage Retained-Set Weighted Blue & Red Descents (with arbitrary stage schedules, weights,
     and iterated off-diagonal page bounds from earlier descents) preserves the universal
     quadratic envelope $\sigma^2 + \tau^2 \le 1$, forcing $B_{\mathrm{pair}} \ge 2$ and
     $B_{\mathrm{cor43}} > \frac{23}{10} = 2.30$.
-/

namespace KimLiuRamsey

set_option exponentiation.threshold 16384

private theorem sb_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind only
private theorem sb_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind only
private theorem sb_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by grind only
private theorem sb_le_of_lt {a b : Rat} (h : a < b) : a ≤ b := by grind only
private theorem sb_lt_irrefl {a : Rat} (h : a < a) : False := by grind only
private theorem sb_eq_of_mul_right {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by grind only

private theorem sb_div_eq_iff {x y z : Rat} (hy : y ≠ 0) : x / y = z ↔ x = z * y := by
  constructor
  · intro h; rw [← h, rat_div_mul_cancel hy]
  · intro h; rw [h, rat_mul_div_cancel hy]

private theorem sb_eq_div_iff {x y z : Rat} (hz : z ≠ 0) : x = y / z ↔ x * z = y := by
  constructor
  · intro h; rw [h, rat_div_mul_cancel hz]
  · intro h; rw [← h, rat_mul_div_cancel hz]

private theorem sb_div_eq_div_iff {x y z w : Rat} (hy : y ≠ 0) (hw : w ≠ 0) :
    x / y = z / w ↔ x * w = z * y := by
  rw [sb_div_eq_iff hy]
  constructor
  · intro h
    rw [h]
    have h1 : (z / w) * y * w = ((z / w) * w) * y := by grind only
    rw [h1, rat_div_mul_cancel hw]
  · intro h
    apply sb_eq_of_mul_right hw
    have h1 : (z / w) * y * w = ((z / w) * w) * y := by grind only
    rw [h1, rat_div_mul_cancel hw, h]

private theorem sb_add_div {x y z : Rat} (hz : z ≠ 0) : x + y / z = (x * z + y) / z := by
  rw [sb_eq_div_iff hz]
  have hdist : (x + y / z) * z = x * z + (y / z) * z := by grind only
  rw [hdist, rat_div_mul_cancel hz]

private theorem sb_sub_div {x y z : Rat} (hz : z ≠ 0) : x - y / z = (x * z - y) / z := by
  rw [sb_eq_div_iff hz]
  have hdist : (x - y / z) * z = x * z - (y / z) * z := by grind only
  rw [hdist, rat_div_mul_cancel hz]

private theorem sb_div_sub {x y z : Rat} (hz : z ≠ 0) : x / z - y = (x - y * z) / z := by
  rw [sb_eq_div_iff hz]
  have hdist : (x / z - y) * z = (x / z) * z - y * z := by grind only
  rw [hdist, rat_div_mul_cancel hz]

private theorem sb_div_add_div {x y z w : Rat} (hy : y ≠ 0) (hw : w ≠ 0) :
    x / y + z / w = (x * w + z * y) / (y * w) := by
  rw [sb_eq_div_iff (by grind only : y * w ≠ 0)]
  have hdist : (x / y + z / w) * (y * w) = ((x / y) * y) * w + ((z / w) * w) * y := by grind only
  rw [hdist, rat_div_mul_cancel hy, rat_div_mul_cancel hw]

private theorem sb_mul_div_assoc {x y z : Rat} (hz : z ≠ 0) : x * (y / z) = (x * y) / z := by
  rw [sb_eq_div_iff hz]
  have hassoc : x * (y / z) * z = x * ((y / z) * z) := by grind only
  rw [hassoc, rat_div_mul_cancel hz]

private theorem sb_div_mul_div {x y z w : Rat} (hy : y ≠ 0) (hw : w ≠ 0) :
    (x / y) * (z / w) = (x * z) / (y * w) := by
  rw [sb_eq_div_iff (by grind only : y * w ≠ 0)]
  have hassoc : (x / y) * (z / w) * (y * w) = ((x / y) * y) * ((z / w) * w) := by grind only
  rw [hassoc, rat_div_mul_cancel hy, rat_div_mul_cancel hw]

private theorem sb_div_div_eq {x y z w : Rat} (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    (x / y) / (z / w) = (x * w) / (y * z) := by
  have hzw_ne : z / w ≠ 0 := by
    intro h0
    have hm := congrArg (fun t => t * w) h0
    rw [rat_div_mul_cancel hw, Rat.zero_mul] at hm
    exact hz hm
  rw [sb_div_eq_iff hzw_ne, sb_div_mul_div (by grind only : y * z ≠ 0) hw,
      sb_div_eq_div_iff hy (by grind only : (y * z) * w ≠ 0)]
  grind only

/-! ## Section 1: Claim 5.1 Sharpness Under Row-Weight Re-Optimization (Kim–Liu line 988) -/

def unifMaskProfile {N : Nat} (S : Fin N → Bool) : Fin N → Rat :=
  fun x => if S x then 1 else 0

def twoBlockPageProfile {N : Nat} (Y Y_R : Fin N → Bool) (v1 v2 : Rat) : Fin N → Rat :=
  fun y => if Y y then (if Y_R y then v1 else v2) else 0

def IsTwoBlockRowRegular {N : Nat} (G : SimpleGraph N) (X_B Y Y_R : Fin N → Bool)
    (k1 k2 : Nat) : Prop :=
  (∀ x : Fin N, X_B x = true → maskCard (fun y => Y y && Y_R y && G.adj x y) = k1) ∧
  (∀ x : Fin N, X_B x = true → maskCard (fun y => Y y && !Y_R y && G.adj x y) = k2)

def IsTwoBlockColRegular {N : Nat} (G : SimpleGraph N) (X_B Y Y_R : Fin N → Bool)
    (r1 r2 : Nat) : Prop :=
  (∀ y : Fin N, Y y = true → Y_R y = true → maskCard (fun x => X_B x && G.adj x y) = r1) ∧
  (∀ y : Fin N, Y y = true → Y_R y = false → maskCard (fun x => X_B x && G.adj x y) = r2)

theorem unifMaskProfile_isProfile {N : Nat} {S : Fin N → Bool} {d : Nat}
    (hd : 1 ≤ d) (hS : 1 ≤ maskCard S) :
    IsProfile S d (unifMaskProfile S) := by
  refine ⟨fun x => by unfold unifMaskProfile; split <;> grind only,
          fun x hx => by unfold unifMaskProfile; simp [hx], ?_⟩
  have hnorm : normPow d (unifMaskProfile S) = ((maskCard S : Nat) : Rat) := by
    rw [maskCard_toRat]; unfold normPow unifMaskProfile
    apply sumFinRat_congr; intro x
    cases S x
    · simp [rat_zero_pow hd]
    · simp [rat_one_pow]
  rw [hnorm]
  exact_mod_cast (by omega : 0 < maskCard S)

theorem blockBilin_scale_left {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (_hd1 : 1 ≤ d1)
    (S T : Fin N → Bool) (c : Rat) (u v : Fin N → Rat) :
    blockBilin G p_star d1 d2 S T (fun x => c * u x) v =
      c ^ (d1 - 1) * blockBilin G p_star d1 d2 S T u v := by
  rw [blockBilin_eq_sum_row, blockBilin_eq_sum_row, ← sumFinRat_mul_left]
  apply sumFinRat_congr; intro x
  cases S x
  · simp
  · simp only [↓reduceIte, rat_mul_pow c (u x) (d1 - 1)]
    grind only

theorem normPow_scale {N d : Nat} (c : Rat) (u : Fin N → Rat) :
    normPow d (fun x => c * u x) = c ^ d * normPow d u := by
  unfold normPow
  rw [← sumFinRat_mul_left]
  apply sumFinRat_congr; intro x
  exact rat_mul_pow c (u x) d

/-- Exact left scale-invariance of `xiVal`: multiplying a row profile by `c > 0` leaves `xiVal` unchanged. -/
theorem xiVal_scale_left {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd1 : 1 ≤ d1)
    (S T : Fin N → Bool) {c : Rat} (hc : 0 < c)
    {u v : Fin N → Rat} (hu : IsProfile S d1 u) (hv : IsProfile T d2 v) :
    xiVal G p_star d1 d2 S T (fun x => c * u x) v =
      xiVal G p_star d1 d2 S T u v := by
  unfold xiVal
  rw [blockBilin_scale_left G p_star hd1 S T c u v, normPow_scale c u]
  have hc_pow_nn : 0 ≤ c ^ (d1 - 1) := rat_pow_nonneg (by grind only) (d1 - 1)
  rw [posPart_mul_nonneg hc_pow_nn,
      rat_mul_pow (c ^ (d1 - 1)) (posPart (blockBilin G p_star d1 d2 S T u v)) (d1 * d2),
      rat_mul_pow (c ^ d1) (normPow d1 u) (d2 * (d1 - 1)),
      ← rat_pow_mul c (d1 - 1) (d1 * d2),
      ← rat_pow_mul c d1 (d2 * (d1 - 1))]
  have hexp : (d1 - 1) * (d1 * d2) = d1 * (d2 * (d1 - 1)) := by ac_rfl
  rw [hexp]
  let K := c ^ (d1 * (d2 * (d1 - 1)))
  have hK_pos : 0 < K := rat_pow_pos hc _
  have hK_ne : K ≠ 0 := by grind only
  have hU_ne : normPow d1 u ^ (d2 * (d1 - 1)) ≠ 0 := by
    have := rat_pow_pos hu.2.2 (d2 * (d1 - 1)); grind only
  have hV_ne : normPow d2 v ^ (d1 * (d2 - 1)) ≠ 0 := by
    have := rat_pow_pos hv.2.2 (d1 * (d2 - 1)); grind only
  change (K * posPart (blockBilin G p_star d1 d2 S T u v) ^ (d1 * d2)) /
      ((K * normPow d1 u ^ (d2 * (d1 - 1))) * normPow d2 v ^ (d1 * (d2 - 1))) =
    posPart (blockBilin G p_star d1 d2 S T u v) ^ (d1 * d2) /
      (normPow d1 u ^ (d2 * (d1 - 1)) * normPow d2 v ^ (d1 * (d2 - 1)))
  grind only

private theorem sum_chi_sub_pstar_mask {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    (M : Fin N → Bool) (x : Fin N) :
    sumFinRat N (fun y => if M y then (chi G x y - p_star) else 0) =
      ((maskCard (fun y => M y && G.adj x y) : Nat) : Rat) - p_star * ((maskCard M : Nat) : Rat) := by
  rw [maskCard_toRat (fun y => M y && G.adj x y), maskCard_toRat M,
      ← sumFinRat_mul_left, ← sumFinRat_sub]
  apply sumFinRat_congr; intro y
  unfold chi
  cases M y <;> cases G.adj x y <;> simp <;> grind only

/-- On a 2-block row-regular graph, for **every** 2-block page profile `v'`, `rowScore` is constant across `X_B`. -/
theorem rowScore_const_of_twoBlockRowRegular {N : Nat} (G : SimpleGraph N) (p_star : Rat) (d2 : Nat)
    {X_B Y Y_R : Fin N → Bool} {k1 k2 : Nat}
    (hreg : IsTwoBlockRowRegular G X_B Y Y_R k1 k2)
    (v1 v2 : Rat) :
    let Y1 : Fin N → Bool := fun y => Y y && Y_R y
    let Y2 : Fin N → Bool := fun y => Y y && !Y_R y
    let s0 : Rat :=
      v1 ^ (d2 - 1) * ((k1 : Rat) - p_star * ((maskCard Y1 : Nat) : Rat)) +
      v2 ^ (d2 - 1) * ((k2 : Rat) - p_star * ((maskCard Y2 : Nat) : Rat))
    ∀ x : Fin N, X_B x = true →
      rowScore G p_star d2 Y (twoBlockPageProfile Y Y_R v1 v2) x = s0 := by
  intro Y1 Y2 s0 x hx
  unfold rowScore twoBlockPageProfile
  have hsplit :
      (fun y : Fin N =>
        if Y y then (if Y y then if Y_R y then v1 else v2 else 0) ^ (d2 - 1) * (chi G x y - p_star) else 0) =
      (fun y : Fin N =>
        v1 ^ (d2 - 1) * (if Y1 y then (chi G x y - p_star) else 0) +
        v2 ^ (d2 - 1) * (if Y2 y then (chi G x y - p_star) else 0)) := by
    funext y; dsimp only [Y1, Y2]
    have hbool : ∀ (b1 b2 : Bool),
        (if b1 then (if b1 then if b2 then v1 else v2 else 0) ^ (d2 - 1) * (chi G x y - p_star) else 0) =
        v1 ^ (d2 - 1) * (if (b1 && b2) then (chi G x y - p_star) else 0) +
        v2 ^ (d2 - 1) * (if (b1 && !b2) then (chi G x y - p_star) else 0) := by
      intro b1 b2; cases b1 <;> cases b2 <;> simp <;> grind only
    exact hbool (Y y) (Y_R y)
  rw [hsplit, sumFinRat_add, sumFinRat_mul_left, sumFinRat_mul_left,
      sum_chi_sub_pstar_mask G p_star Y1 x, sum_chi_sub_pstar_mask G p_star Y2 x]
  dsimp only [Y1, Y2, s0]
  rw [hreg.1 x hx, hreg.2 x hx]

/-- **Main Open Problem 2 Resolution (`row_reoptimization_exact_invariance`, Kim–Liu Section 8, line 988):**
    On any finite graph `G` whose `(X_B, Y_R)` and `(X_B, Y \ Y_R)` blocks are row-regular,
    for **every** new 2-block page profile `v' = twoBlockPageProfile Y Y_R v1 v2` (`IsProfile Y d2 v'`)
    and **every** arbitrary re-optimized row profile `u' : Fin N → Rat` (`IsProfile X_B d1 u'`),
    `xiVal G p_star d1 d2 X_B Y u' v' ≤ xiVal G p_star d1 d2 X_B Y (unifMaskProfile X_B) v'`.
    Moreover, if `0 < normPow d2 (optColProfile G p_star d1 X_B Y (unifMaskProfile X_B))`, then
    `xiVal G p_star d1 d2 X_B Y u' v' ≤ xiVal G p_star d1 d2 X_B Y (unifMaskProfile X_B) (optColProfile G p_star d1 X_B Y (unifMaskProfile X_B))`,
    with exact equality attained at `u' = unifMaskProfile X_B` and `v' = optColProfile ... (unifMaskProfile X_B)`. -/
theorem row_reoptimization_exact_invariance {N : Nat} (G : SimpleGraph N) (p_star : Rat)
    {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2)
    {X_B Y Y_R : Fin N → Bool} {k1 k2 : Nat}
    (hreg : IsTwoBlockRowRegular G X_B Y Y_R k1 k2)
    {v1 v2 : Rat}
    (hv' : IsProfile Y d2 (twoBlockPageProfile Y Y_R v1 v2))
    {u' : Fin N → Rat} (hu' : IsProfile X_B d1 u') :
    let v' := twoBlockPageProfile Y Y_R v1 v2
    xiVal G p_star d1 d2 X_B Y u' v' ≤
      xiVal G p_star d1 d2 X_B Y (unifMaskProfile X_B) v' ∧
    (0 < normPow d2 (optColProfile G p_star d1 X_B Y (unifMaskProfile X_B)) →
      xiVal G p_star d1 d2 X_B Y u' v' ≤
        xiVal G p_star d1 d2 X_B Y (unifMaskProfile X_B)
          (optColProfile G p_star d1 X_B Y (unifMaskProfile X_B))) := by
  intro v'
  have hXB_card : 1 ≤ maskCard X_B := maskCard_pos_of_isProfile (by omega) hu'
  have hunif_prof : IsProfile X_B d1 (unifMaskProfile X_B) :=
    unifMaskProfile_isProfile (by omega) hXB_card
  let Y1 : Fin N → Bool := fun y => Y y && Y_R y
  let Y2 : Fin N → Bool := fun y => Y y && !Y_R y
  let s0 : Rat :=
    v1 ^ (d2 - 1) * ((k1 : Rat) - p_star * ((maskCard Y1 : Nat) : Rat)) +
    v2 ^ (d2 - 1) * ((k2 : Rat) - p_star * ((maskCard Y2 : Nat) : Rat))
  have hscore := rowScore_const_of_twoBlockRowRegular G p_star d2 hreg v1 v2
  have hopt_eq : optRowProfile G p_star d2 X_B Y v' =
      (fun x => posPart s0 * unifMaskProfile X_B x) := by
    funext x; unfold optRowProfile unifMaskProfile
    cases hXx : X_B x
    · simp
    · simp only [↓reduceIte, Rat.mul_one]
      dsimp only [v']
      rw [hscore x hXx]
  have hrow_hb := row_holder_bound G p_star hd1 X_B Y hu' hv'
  have hV_pow_pos : 0 < normPow d2 v' ^ (d1 * (d2 - 1)) := rat_pow_pos hv'.2.2 _
  have hpart1 : xiVal G p_star d1 d2 X_B Y u' v' ≤
      xiVal G p_star d1 d2 X_B Y (unifMaskProfile X_B) v' := by
    by_cases hs_pos : 0 < posPart s0
    · have huopt_pos : 0 < normPow d1 (optRowProfile G p_star d2 X_B Y v') := by
        rw [hopt_eq, normPow_scale]
        exact Rat.mul_pos (rat_pow_pos hs_pos d1) hunif_prof.2.2
      obtain ⟨_, heq_opt⟩ := optRowProfile_xiVal_eq G p_star hd1 X_B Y hv' huopt_pos
      rw [← heq_opt] at hrow_hb
      have hle_opt := rat_le_of_mul_le_mul_right hV_pow_pos hrow_hb
      rw [hopt_eq, xiVal_scale_left G p_star (by omega) X_B Y hs_pos hunif_prof hv'] at hle_opt
      exact hle_opt
    · have hs_zero : posPart s0 = 0 := by have := posPart_nonneg s0; grind only
      have huopt_z : normPow d1 (optRowProfile G p_star d2 X_B Y v') ^ d2 = 0 := by
        rw [hopt_eq, normPow_scale, hs_zero, rat_zero_pow (by omega), Rat.zero_mul, rat_zero_pow (by omega)]
      rw [huopt_z] at hrow_hb
      have hxi_nn := xiVal_nonneg G p_star d1 d2 X_B Y hu' hv'
      have hxi_le0 : xiVal G p_star d1 d2 X_B Y u' v' ≤ 0 := by
        apply rat_le_of_mul_le_mul_right hV_pow_pos
        rw [Rat.zero_mul]; exact hrow_hb
      have hxi_z : xiVal G p_star d1 d2 X_B Y u' v' = 0 := by grind only
      rw [hxi_z]
      exact xiVal_nonneg G p_star d1 d2 X_B Y hunif_prof hv'
  refine ⟨hpart1, ?_⟩
  intro hvopt_pos
  have hcol_hb := col_holder_bound G p_star hd2 X_B Y hunif_prof hv'
  obtain ⟨_, heq_col⟩ := optColProfile_xiVal_eq G p_star hd2 X_B Y hunif_prof hvopt_pos
  rw [← heq_col] at hcol_hb
  have hU_pow_pos : 0 < normPow d1 (unifMaskProfile X_B) ^ (d2 * (d1 - 1)) :=
    rat_pow_pos hunif_prof.2.2 _
  exact Rat.le_trans hpart1 (rat_le_of_mul_le_mul_right hU_pow_pos hcol_hb)

/-! ### Constructive Finite Graph Realization (`exists_sharp_two_block_graph`) -/

private theorem sumFinNat_split_at : ∀ (m s N : Nat) (hms : m + s = N) (f : Fin N → Nat),
    sumFinNat N f =
      sumFinNat m (fun i => f ⟨i.val, by have := i.isLt; omega⟩) +
      sumFinNat s (fun j => f ⟨m + j.val, by have := j.isLt; omega⟩)
  | m, 0, N, hms, f => by
    have hmN : m = N := by omega
    subst hmN
    simp [sumFinNat]
  | m, s + 1, N, hms, f => by
    cases N with
    | zero => omega
    | succ N' =>
      have hms' : m + s = N' := by omega
      simp only [sumFinNat]
      rw [sumFinNat_split_at m s N' hms' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      have hidx : (⟨N', Nat.lt_succ_self N'⟩ : Fin (N' + 1)) = ⟨m + s, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      dsimp only
      rw [hidx]; omega

private theorem sumFinNat_lt_prefix : ∀ (D k : Nat), k ≤ D →
    sumFinNat D (fun t => if t.val < k then 1 else 0) = k
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | D + 1, k, hk => by
    by_cases htop : k = D + 1
    · subst htop
      simp only [sumFinNat]
      have h1 : (fun i : Fin D => if i.val < D + 1 then 1 else 0) =
          (fun i : Fin D => if i.val < D then 1 else 0) := by
        funext i; have := i.isLt; simp [this, Nat.lt_succ_of_lt this]
      rw [h1, sumFinNat_lt_prefix D D (Nat.le_refl D)]
      simp
    · simp only [sumFinNat]
      have hnot : ¬ (D < k) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      exact sumFinNat_lt_prefix D k (by omega)

private theorem sum_mod_lt_one_period {D k : Nat} (hD : 1 ≤ D) (hk : k ≤ D) :
    ∀ c : Nat, sumFinNat D (fun t => if (c + t.val) % D < k then 1 else 0) = k
  | 0 => by
    have h0 : (fun t : Fin D => if (0 + t.val) % D < k then 1 else 0) =
        (fun t : Fin D => if t.val < k then 1 else 0) := by
      funext t; rw [Nat.zero_add, Nat.mod_eq_of_lt t.isLt]
    rw [h0]; exact sumFinNat_lt_prefix D k hk
  | c + 1 => by
    have ih := sum_mod_lt_one_period hD hk c
    have hsplit1 : 1 + (D - 1) = D := by omega
    have hsplit2 : (D - 1) + 1 = D := by omega
    have h_ih := sumFinNat_split_at 1 (D - 1) D hsplit1
      (fun t => if (c + t.val) % D < k then 1 else 0)
    have h_cur := sumFinNat_split_at (D - 1) 1 D hsplit2
      (fun t => if (c + 1 + t.val) % D < k then 1 else 0)
    have hmid : sumFinNat (D - 1) (fun j : Fin (D - 1) => if (c + 1 + j.val) % D < k then 1 else 0) =
        sumFinNat (D - 1) (fun j : Fin (D - 1) => if (c + (1 + j.val)) % D < k then 1 else 0) := by
      apply sumFinNat_congr; intro j
      have ha : c + 1 + j.val = c + (1 + j.val) := by omega
      rw [ha]
    have hwrap : sumFinNat 1 (fun j : Fin 1 => if (c + 1 + (D - 1 + j.val)) % D < k then 1 else 0) =
        sumFinNat 1 (fun i : Fin 1 => if (c + i.val) % D < k then 1 else 0) := by
      simp only [sumFinNat, Nat.zero_add, Nat.add_zero]
      have hmod_eq : (c + 1 + (D - 1)) % D = c % D := by
        have ha : c + 1 + (D - 1) = c + D := by omega
        rw [ha, Nat.add_mod_right]
      simp only [hmod_eq]
    rw [h_cur]
    rw [h_ih] at ih
    dsimp only at ih ⊢
    rw [hmid, hwrap, Nat.add_comm]
    exact ih

private theorem sum_mod_lt_mult_period {D k : Nat} (hD : 1 ≤ D) (hk : k ≤ D) :
    ∀ (b c : Nat), sumFinNat (b * D) (fun t => if (c + t.val) % D < k then 1 else 0) = b * k
  | 0, _ => by rw [Nat.zero_mul, Nat.zero_mul]; rfl
  | b + 1, c => by
    have hsp : b * D + D = (b + 1) * D := by rw [Nat.succ_mul]
    rw [sumFinNat_split_at (b * D) D ((b + 1) * D) hsp]
    dsimp only
    rw [sum_mod_lt_mult_period hD hk b c]
    have h2 : sumFinNat D (fun j : Fin D => if (c + (b * D + j.val)) % D < k then 1 else 0) =
        sumFinNat D (fun j : Fin D => if ((c + b * D) + j.val) % D < k then 1 else 0) := by
      apply sumFinNat_congr; intro j
      have ha : c + (b * D + j.val) = (c + b * D) + j.val := by omega
      rw [ha]
    rw [h2, sum_mod_lt_one_period hD hk (c + b * D), Nat.succ_mul]

private theorem maskCard_interval_mod_lt {N L b D k : Nat}
    (hD : 1 ≤ D) (hk : k ≤ D) (hL : L + b * D ≤ N) (c : Nat) :
    maskCard (fun u : Fin N =>
      decide (L ≤ u.val) && decide (u.val < L + b * D) && decide ((c + u.val) % D < k)) = b * k := by
  unfold maskCard
  have hsp1 : (L + b * D) + (N - (L + b * D)) = N := by omega
  rw [sumFinNat_split_at (L + b * D) (N - (L + b * D)) N hsp1]
  have htail : sumFinNat (N - (L + b * D)) (fun j : Fin (N - (L + b * D)) =>
      if (decide (L ≤ L + b * D + j.val) && decide (L + b * D + j.val < L + b * D) &&
          decide ((c + (L + b * D + j.val)) % D < k)) = true then 1 else 0) = 0 := by
    have h0 : (fun j : Fin (N - (L + b * D)) =>
        if (decide (L ≤ L + b * D + j.val) && decide (L + b * D + j.val < L + b * D) &&
            decide ((c + (L + b * D + j.val)) % D < k)) = true then 1 else 0) = fun _ => 0 := by
      funext j
      have hnot : ¬ (L + b * D + j.val < L + b * D) := by omega
      simp [hnot]
    rw [h0, sumFinNat_const, Nat.mul_zero]
  dsimp only
  rw [htail, Nat.add_zero]
  rw [sumFinNat_split_at L (b * D) (L + b * D) rfl]
  dsimp only
  have hhead : sumFinNat L (fun i : Fin L =>
      if (decide (L ≤ i.val) && decide (i.val < L + b * D) &&
          decide ((c + i.val) % D < k)) = true then 1 else 0) = 0 := by
    have h0 : (fun i : Fin L =>
        if (decide (L ≤ i.val) && decide (i.val < L + b * D) &&
            decide ((c + i.val) % D < k)) = true then 1 else 0) = fun _ => 0 := by
      funext i
      have hnot : ¬ (L ≤ i.val) := by have := i.isLt; omega
      simp [hnot]
    rw [h0, sumFinNat_const, Nat.mul_zero]
  rw [hhead, Nat.zero_add]
  have hmid : sumFinNat (b * D) (fun j : Fin (b * D) =>
      if (decide (L ≤ L + j.val) && decide (L + j.val < L + b * D) &&
          decide ((c + (L + j.val)) % D < k)) = true then 1 else 0) =
      sumFinNat (b * D) (fun j : Fin (b * D) => if ((c + L) + j.val) % D < k then 1 else 0) := by
    apply sumFinNat_congr; intro j
    have h1 : L ≤ L + j.val := by omega
    have h2 : L + j.val < L + b * D := by have := j.isLt; omega
    have ha : c + (L + j.val) = (c + L) + j.val := by omega
    simp [h1, h2, ha]
  rw [hmid]
  exact sum_mod_lt_mult_period hD hk b (c + L)

private def blockTag (aB aR bR D u : Nat) : Nat :=
  if u = 0 then 0
  else if u < 1 + aB * D then 1
  else if u < 1 + aB * D + aR * D then 2
  else if u < 1 + aB * D + aR * D + bR * D then 3
  else 4

private def pairBlockAdj (D k11 k12 k21 k22 t1 t2 s : Nat) : Bool :=
  if (t1 = 0 && (t2 = 2 || t2 = 3)) || (t2 = 0 && (t1 = 2 || t1 = 3)) then true
  else if (t1 = 1 && t2 = 3) || (t1 = 3 && t2 = 1) then decide (s % D < k11)
  else if (t1 = 1 && t2 = 4) || (t1 = 4 && t2 = 1) then decide (s % D < k12)
  else if (t1 = 2 && t2 = 3) || (t1 = 3 && t2 = 2) then decide (s % D < k21)
  else if (t1 = 2 && t2 = 4) || (t1 = 4 && t2 = 2) then decide (s % D < k22)
  else false

private theorem pairBlockAdj_symm (D k11 k12 k21 k22 t1 t2 s : Nat) :
    pairBlockAdj D k11 k12 k21 k22 t1 t2 s = pairBlockAdj D k11 k12 k21 k22 t2 t1 s := by
  unfold pairBlockAdj
  by_cases h01 : t1 = 0 <;> by_cases h02 : t2 = 0 <;>
  by_cases h11 : t1 = 1 <;> by_cases h12 : t2 = 1 <;>
  by_cases h21 : t1 = 2 <;> by_cases h22 : t2 = 2 <;>
  by_cases h31 : t1 = 3 <;> by_cases h32 : t2 = 3 <;>
  by_cases h41 : t1 = 4 <;> by_cases h42 : t2 = 4 <;>
  simp [h01, h02, h11, h12, h21, h22, h31, h32, h41, h42]

private theorem pairBlockAdj_diag (D k11 k12 k21 k22 t s : Nat) :
    pairBlockAdj D k11 k12 k21 k22 t t s = false := by
  unfold pairBlockAdj
  by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> by_cases h2 : t = 2 <;>
  by_cases h3 : t = 3 <;> by_cases h4 : t = 4 <;>
  simp [h0, h1, h2, h3, h4]

/-- Explicit finite loopless symmetric `SimpleGraph` realizing any rational $2 \times 2$ block densities
    $k_{\alpha,\beta} / D$ on $(X_B \sqcup X_R) \times (Y_R \sqcup Y_{\bar R})$ together with pivot vertex `0`. -/
def circulantTwoBlockGraph (D aB aR bR bNR k11 k12 k21 k22 : Nat) :
    SimpleGraph (1 + aB * D + aR * D + bR * D + bNR * D) where
  adj u v :=
    pairBlockAdj D k11 k12 k21 k22
      (blockTag aB aR bR D u.val)
      (blockTag aB aR bR D v.val)
      (u.val + v.val)
  symm u v := by
    rw [Nat.add_comm u.val v.val]
    exact pairBlockAdj_symm D k11 k12 k21 k22 _ _ _
  loopless u := pairBlockAdj_diag D k11 k12 k21 k22 _ _

/-- **Constructive Non-Vacuity & Sharp Finite Realization (`exists_sharp_two_block_graph`):**
    For **every** denominator `D ≥ 1`, positive block multiplicities `aB, aR, bR, bNR ≥ 1`, and
    degree parameters `k11, k12, k21, k22 ≤ D`, there exists an explicit finite `SimpleGraph N`,
    disjoint masks `X, Y`, and pivot vertex `v0` with `X v0 = true` such that:
    - `blueNbrMask G X v0`, `redNbrMask G X v0`, `redPageMask G Y v0` have exact sizes
      `aB * D`, `aR * D`, `bR * D` (with `|Y| = (bR + bNR) * D`), and
    - `(blueNbrMask G X v0, Y, redPageMask G Y v0)` is **simultaneously** row-regular with degrees
      `(bR * k11, bNR * k12)` and column-regular with degrees `(aB * k11, aB * k12)`. -/
theorem exists_sharp_two_block_graph
    {D aB aR bR bNR k11 k12 k21 k22 : Nat}
    (hD : 1 ≤ D) (haB : 1 ≤ aB) (haR : 1 ≤ aR) (hbR : 1 ≤ bR) (hbNR : 1 ≤ bNR)
    (hk11 : k11 ≤ D) (hk12 : k12 ≤ D) (_hk21 : k21 ≤ D) (_hk22 : k22 ≤ D) :
    let N := 1 + aB * D + aR * D + bR * D + bNR * D
    ∃ (G : SimpleGraph N) (X Y : Fin N → Bool) (v0 : Fin N),
      DisjointMask X Y ∧
      X v0 = true ∧
      maskCard (blueNbrMask G X v0) = aB * D ∧
      maskCard (redNbrMask G X v0) = aR * D ∧
      maskCard (redPageMask G Y v0) = bR * D ∧
      maskCard Y = (bR + bNR) * D ∧
      IsTwoBlockRowRegular G (blueNbrMask G X v0) Y (redPageMask G Y v0) (bR * k11) (bNR * k12) ∧
      IsTwoBlockColRegular G (blueNbrMask G X v0) Y (redPageMask G Y v0) (aB * k11) (aB * k12) := by
  intro N
  have hN_def : N = 1 + aB * D + aR * D + bR * D + bNR * D := rfl
  let G := circulantTwoBlockGraph D aB aR bR bNR k11 k12 k21 k22
  let L_XR := 1 + aB * D
  let L_YR := 1 + aB * D + aR * D
  let L_YNR := 1 + aB * D + aR * D + bR * D
  have hLXR_def : L_XR = 1 + aB * D := rfl
  have hLYR_def : L_YR = 1 + aB * D + aR * D := rfl
  have hLYNR_def : L_YNR = 1 + aB * D + aR * D + bR * D := rfl
  have haBD_pos : 1 ≤ aB * D := Nat.mul_pos haB hD
  have haRD_pos : 1 ≤ aR * D := Nat.mul_pos haR hD
  have hbRD_pos : 1 ≤ bR * D := Nat.mul_pos hbR hD
  have hbNRD_pos : 1 ≤ bNR * D := Nat.mul_pos hbNR hD
  let v0 : Fin N := ⟨0, by omega⟩
  let X : Fin N → Bool := fun u => decide (u.val < L_YR)
  let Y : Fin N → Bool := fun u => decide (L_YR ≤ u.val)
  have hdisj : DisjointMask X Y := by
    intro u hu; dsimp only [X, Y] at hu ⊢
    simp only [decide_eq_true_eq] at hu
    have hnot : ¬ (L_YR ≤ u.val) := by omega
    simp [hnot]
  have hXv0 : X v0 = true := by
    dsimp only [X, v0]; simp; omega
  have hXB_eq : blueNbrMask G X v0 =
      (fun u : Fin N => decide (1 ≤ u.val) && decide (u.val < 1 + aB * D)) := by
    funext u; unfold blueNbrMask; dsimp only [G, circulantTwoBlockGraph, X, v0, L_YR]
    have htag0 : blockTag aB aR bR D 0 = 0 := by unfold blockTag; rfl
    rw [htag0]
    by_cases hu0 : u.val = 0
    · have hfin : u = ⟨0, by omega⟩ := Fin.ext hu0
      simp [hfin]
    · have hne : u ≠ ⟨0, by omega⟩ := fun h => hu0 (congrArg (fun z => z.val) h)
      by_cases h1 : u.val < 1 + aB * D
      · have htag1 : blockTag aB aR bR D u.val = 1 := by unfold blockTag; simp [hu0, h1]
        have hlt_YR : u.val < 1 + aB * D + aR * D := by omega
        have hge1 : 1 ≤ u.val := by omega
        rw [htag1]; unfold pairBlockAdj; simp [hne, hlt_YR, hge1, h1]
      · by_cases h2 : u.val < 1 + aB * D + aR * D
        · have htag2 : blockTag aB aR bR D u.val = 2 := by unfold blockTag; simp [hu0, h1, h2]
          rw [htag2]; unfold pairBlockAdj; simp [hne, h2, h1]
        · simp [h2, h1]
  have hXR_eq : redNbrMask G X v0 =
      (fun u : Fin N => decide (L_XR ≤ u.val) && decide (u.val < L_XR + aR * D)) := by
    funext u; unfold redNbrMask; dsimp only [G, circulantTwoBlockGraph, X, v0, L_YR, L_XR]
    have htag0 : blockTag aB aR bR D 0 = 0 := by unfold blockTag; rfl
    rw [htag0]
    by_cases hu0 : u.val = 0
    · have hfin : u = ⟨0, by omega⟩ := Fin.ext hu0
      have hnot : ¬ (1 + aB * D ≤ 0) := by omega
      simp only [hfin, hnot]
      rw [htag0, pairBlockAdj_diag]
      simp
    · by_cases h1 : u.val < 1 + aB * D
      · have htag1 : blockTag aB aR bR D u.val = 1 := by unfold blockTag; simp [hu0, h1]
        have hnot : ¬ (1 + aB * D ≤ u.val) := by omega
        rw [htag1]; unfold pairBlockAdj; simp [hnot]
      · by_cases h2 : u.val < 1 + aB * D + aR * D
        · have htag2 : blockTag aB aR bR D u.val = 2 := by unfold blockTag; simp [hu0, h1, h2]
          have hge : 1 + aB * D ≤ u.val := by omega
          rw [htag2]; unfold pairBlockAdj; simp [h2, hge]
        · have hnot : ¬ (u.val < 1 + aB * D + aR * D) := h2
          simp [hnot]
  have hYR_eq : redPageMask G Y v0 =
      (fun u : Fin N => decide (L_YR ≤ u.val) && decide (u.val < L_YR + bR * D)) := by
    funext u; unfold redPageMask; dsimp only [G, circulantTwoBlockGraph, Y, v0, L_YR]
    have htag0 : blockTag aB aR bR D 0 = 0 := by unfold blockTag; rfl
    rw [htag0]
    by_cases hge : 1 + aB * D + aR * D ≤ u.val
    · have hu0 : u.val ≠ 0 := by omega
      have h1 : ¬ (u.val < 1 + aB * D) := by omega
      have h2 : ¬ (u.val < 1 + aB * D + aR * D) := by omega
      by_cases h3 : u.val < 1 + aB * D + aR * D + bR * D
      · have htag3 : blockTag aB aR bR D u.val = 3 := by unfold blockTag; simp [hu0, h1, h2, h3]
        rw [htag3]; unfold pairBlockAdj; simp [hge, h3]
      · have htag4 : blockTag aB aR bR D u.val = 4 := by unfold blockTag; simp [hu0, h1, h2, h3]
        rw [htag4]; unfold pairBlockAdj; simp [hge, h3]
    · simp [hge]
  have hcard_int : ∀ (L b : Nat), L + b * D ≤ N →
      maskCard (fun u : Fin N => decide (L ≤ u.val) && decide (u.val < L + b * D)) = b * D := by
    intro L b hL
    have hm := maskCard_interval_mod_lt (N := N) (L := L) (b := b) (D := D) (k := D)
      hD (Nat.le_refl D) hL 0
    have hcongr : (fun u : Fin N =>
        decide (L ≤ u.val) && decide (u.val < L + b * D) && decide ((0 + u.val) % D < D)) =
        (fun u : Fin N => decide (L ≤ u.val) && decide (u.val < L + b * D)) := by
      funext u
      have hmod : u.val % D < D := Nat.mod_lt _ (by omega)
      simp [hmod]
    rw [hcongr] at hm; exact hm
  have hcard_XB : maskCard (blueNbrMask G X v0) = aB * D := by
    rw [hXB_eq]; exact hcard_int 1 aB (by omega)
  have hcard_XR : maskCard (redNbrMask G X v0) = aR * D := by
    rw [hXR_eq]; exact hcard_int L_XR aR (by omega)
  have hcard_YR : maskCard (redPageMask G Y v0) = bR * D := by
    rw [hYR_eq]; exact hcard_int L_YR bR (by omega)
  have hY_int : Y = (fun u : Fin N => decide (L_YR ≤ u.val) && decide (u.val < L_YR + (bR + bNR) * D)) := by
    funext u; dsimp only [Y]
    have hlen : L_YR + (bR + bNR) * D = N := by
      rw [Nat.add_mul]; omega
    rw [hlen]; simp [u.isLt]
  have hcard_Y : maskCard Y = (bR + bNR) * D := by
    rw [hY_int]; exact hcard_int L_YR (bR + bNR) (by rw [Nat.add_mul]; omega)
  refine ⟨G, X, Y, v0, hdisj, hXv0, hcard_XB, hcard_XR, hcard_YR, hcard_Y, ?_, ?_⟩
  · -- Row regularity of `(X_B, Y_R)` and `(X_B, Y \ Y_R)`:
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [hXB_eq] at hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      have htag_x : blockTag aB aR bR D x.val = 1 := by
        unfold blockTag
        have hx0 : x.val ≠ 0 := by omega
        simp [hx0, hx.2]
      have hmask_eq : (fun y : Fin N => Y y && redPageMask G Y v0 y && G.adj x y) =
          (fun y : Fin N =>
            decide (L_YR ≤ y.val) && decide (y.val < L_YR + bR * D) &&
            decide ((x.val + y.val) % D < k11)) := by
        funext y; rw [hYR_eq]; dsimp only [Y, G, circulantTwoBlockGraph, L_YR]
        by_cases hy1 : 1 + aB * D + aR * D ≤ y.val
        · by_cases hy2 : y.val < 1 + aB * D + aR * D + bR * D
          · have hy0 : y.val ≠ 0 := by omega
            have hn1 : ¬ (y.val < 1 + aB * D) := by omega
            have hn2 : ¬ (y.val < 1 + aB * D + aR * D) := by omega
            have htag_y : blockTag aB aR bR D y.val = 3 := by
              unfold blockTag; simp [hy0, hn1, hn2, hy2]
            rw [htag_x, htag_y]; unfold pairBlockAdj; simp [hy1, hy2]
          · simp [hy1, hy2]
        · simp [hy1]
      rw [hmask_eq]
      exact maskCard_interval_mod_lt hD hk11 (by omega) x.val
    · intro x hx
      rw [hXB_eq] at hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      have htag_x : blockTag aB aR bR D x.val = 1 := by
        unfold blockTag
        have hx0 : x.val ≠ 0 := by omega
        simp [hx0, hx.2]
      have hmask_eq : (fun y : Fin N => Y y && !redPageMask G Y v0 y && G.adj x y) =
          (fun y : Fin N =>
            decide (L_YNR ≤ y.val) && decide (y.val < L_YNR + bNR * D) &&
            decide ((x.val + y.val) % D < k12)) := by
        funext y; rw [hYR_eq]; dsimp only [Y, G, circulantTwoBlockGraph, L_YR, L_YNR]
        by_cases hy1 : 1 + aB * D + aR * D ≤ y.val
        · by_cases hy2 : y.val < 1 + aB * D + aR * D + bR * D
          · have hn_ge : ¬ (1 + aB * D + aR * D + bR * D ≤ y.val) := by omega
            simp [hy1, hy2, hn_ge]
          · have hge_nr : 1 + aB * D + aR * D + bR * D ≤ y.val := by omega
            have hlt_nr : y.val < 1 + aB * D + aR * D + bR * D + bNR * D := y.isLt
            have hy0 : y.val ≠ 0 := by omega
            have hn1 : ¬ (y.val < 1 + aB * D) := by omega
            have hn2 : ¬ (y.val < 1 + aB * D + aR * D) := by omega
            have htag_y : blockTag aB aR bR D y.val = 4 := by
              unfold blockTag; simp [hy0, hn1, hn2, hy2]
            rw [htag_x, htag_y]; unfold pairBlockAdj; simp [hy1, hy2, hge_nr, hlt_nr]
        · have hn_ge : ¬ (1 + aB * D + aR * D + bR * D ≤ y.val) := by omega
          simp [hy1, hn_ge]
      rw [hmask_eq]
      exact maskCard_interval_mod_lt hD hk12 (by omega) x.val
  · -- Column regularity of `(X_B, Y_R)` and `(X_B, Y \ Y_R)`:
    refine ⟨?_, ?_⟩
    · intro y hy hYR
      rw [hYR_eq] at hYR; simp only [Bool.and_eq_true, decide_eq_true_eq] at hYR
      have htag_y : blockTag aB aR bR D y.val = 3 := by
        unfold blockTag
        have hy0 : y.val ≠ 0 := by omega
        have hn1 : ¬ (y.val < 1 + aB * D) := by omega
        have hn2 : ¬ (y.val < 1 + aB * D + aR * D) := by omega
        have hy3 : y.val < 1 + aB * D + aR * D + bR * D := by omega
        simp [hy0, hn1, hn2, hy3]
      have hmask_eq : (fun x : Fin N => blueNbrMask G X v0 x && G.adj x y) =
          (fun x : Fin N =>
            decide (1 ≤ x.val) && decide (x.val < 1 + aB * D) &&
            decide ((y.val + x.val) % D < k11)) := by
        funext x; rw [hXB_eq]; dsimp only [G, circulantTwoBlockGraph]
        by_cases hx1 : 1 ≤ x.val
        · by_cases hx2 : x.val < 1 + aB * D
          · have hx0 : x.val ≠ 0 := by omega
            have htag_x : blockTag aB aR bR D x.val = 1 := by unfold blockTag; simp [hx0, hx2]
            rw [htag_x, htag_y, Nat.add_comm x.val y.val]; unfold pairBlockAdj; simp [hx1, hx2]
          · simp [hx1, hx2]
        · simp [hx1]
      rw [hmask_eq]
      exact maskCard_interval_mod_lt hD hk11 (by omega) y.val
    · intro y hy hYRf
      dsimp only [Y, L_YR] at hy; simp only [decide_eq_true_eq] at hy
      rw [hYR_eq] at hYRf; dsimp only [L_YR] at hYRf
      have hy2 : ¬ (y.val < 1 + aB * D + aR * D + bR * D) := by
        intro hlt
        have ht : (decide (1 + aB * D + aR * D ≤ y.val) && decide (y.val < 1 + aB * D + aR * D + bR * D)) = true := by
          simp [hy, hlt]
        rw [ht] at hYRf; contradiction
      have htag_y : blockTag aB aR bR D y.val = 4 := by
        unfold blockTag
        have hy0 : y.val ≠ 0 := by omega
        have hn1 : ¬ (y.val < 1 + aB * D) := by omega
        have hn2 : ¬ (y.val < 1 + aB * D + aR * D) := by omega
        simp [hy0, hn1, hn2, hy2]
      have hmask_eq : (fun x : Fin N => blueNbrMask G X v0 x && G.adj x y) =
          (fun x : Fin N =>
            decide (1 ≤ x.val) && decide (x.val < 1 + aB * D) &&
            decide ((y.val + x.val) % D < k12)) := by
        funext x; rw [hXB_eq]; dsimp only [G, circulantTwoBlockGraph]
        by_cases hx1 : 1 ≤ x.val
        · by_cases hx2 : x.val < 1 + aB * D
          · have hx0 : x.val ≠ 0 := by omega
            have htag_x : blockTag aB aR bR D x.val = 1 := by unfold blockTag; simp [hx0, hx2]
            rw [htag_x, htag_y, Nat.add_comm x.val y.val]; unfold pairBlockAdj; simp [hx1, hx2]
          · simp [hx1, hx2]
        · simp [hx1]
      rw [hmask_eq]
      exact maskCard_interval_mod_lt hD hk12 (by omega) y.val

/-! ## Section 2: Large-$r$ Asymptotics & $r \ge 5$ Phase Transition of Theorem 6.3 (Kim–Liu line 986) -/

/-- Exact root-free rational predicate for $\lambda < \kappa(p, \mu, wn/wd)$ (Kim–Liu Definition 4.1). -/
def IsBelowKappa (p mu : Rat) (wn wd : Nat) (lam : Rat) : Prop :=
  0 < p ∧ p < 1 ∧ 0 < mu ∧ mu < 1 ∧ 0 < lam ∧ 1 ≤ wn ∧ 1 ≤ wd ∧
  ∃ M : Nat, 1 ≤ M ∧
    ∀ (b η : Rat), 0 < b → b < 1 → 0 ≤ η →
      b ^ wn * phiApprox M p η ^ wd ≤ mu ^ wn →
      lam ^ wd < (1 - b) ^ wn * p ^ wd * fApprox M (-(b * η) / (1 - b)) ^ wd

theorem isBelowKappa_params {p mu : Rat} {wn wd : Nat} {lam : Rat}
    (hk : IsBelowKappa p mu wn wd lam) :
    0 < p ∧ p < 1 ∧ 0 < mu ∧ mu < 1 ∧ 0 < lam ∧ 1 ≤ wn ∧ 1 ≤ wd :=
  ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1⟩

/-- **Zero-Loss Soundness of `KappaCert` for `IsBelowKappa` (`kappaCert_isBelowKappa`):**
    Every certified `c : KappaCert` (all 50 certificates across `KappaWitness.lean` and
    `DescentCerts.lean`) satisfies `IsBelowKappa c.p c.mu c.wn c.wd c.lam`. -/
theorem kappaCert_isBelowKappa (c : KappaCert) :
    IsBelowKappa c.p c.mu c.wn c.wd c.lam := by
  have hwn1 : 1 ≤ c.wn := c.h_nat.1
  have hwd1 : 1 ≤ c.wd := c.h_nat.2.1
  have hkm2 : 2 ≤ c.km := c.h_nat.2.2.1
  have hM1 : 1 ≤ c.M := by unfold KappaCert.M; exact Nat.mul_pos (by omega) (by omega)
  have hp_star_pos : 0 < c.p_star := c.p_star_pos
  have hp1 : c.p < 1 := c.h_param.2.1
  have hmu0 : 0 < c.mu := c.h_param.2.2.1
  have hmu1 : c.mu < 1 := c.h_param.2.2.2.1
  have hlam0 : 0 < c.lam := c.h_param.2.2.2.2.1
  have hrlam0 : 0 < c.r_lam := c.h_param.2.2.2.2.2
  have hp_star_lt : c.p_star < c.p := by
    unfold KappaCert.p_star
    have hM_pos : (0 : Rat) < ((c.km * c.wn : Nat) : Rat) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < c.km) (by omega : 0 < c.wn)
    have := rat_div_pos (by grind only : (0 : Rat) < 1) hM_pos
    grind only
  have hp0 : 0 < c.p := by grind only
  refine ⟨hp0, hp1, hmu0, hmu1, hlam0, hwn1, hwd1, c.M, hM1, ?_⟩
  intro b η hb0 hb1 hη hBlue_le
  have hchord : phiApprox c.M c.p_star η ≤ phiApprox c.M c.p η :=
    chord_convex_fApprox hM1 (by grind only) (by grind only) hp1 η
  have hphi_ge1 : 1 ≤ phiApprox c.M c.p_star η :=
    phi_fApprox_ge_one hM1 (by grind only) c.p_star_lt_one η
  have heps_lt : (1 - epsBlue) * phiApprox c.M c.p_star η < phiApprox c.M c.p η := by
    have heps_pos : 0 < epsBlue := by unfold epsBlue; grind only
    have hm := rat_mul_le_mul_left hphi_ge1 (by grind only : 0 ≤ epsBlue)
    grind only
  have heps_nn : 0 ≤ (1 - epsBlue) * phiApprox c.M c.p_star η :=
    Rat.mul_nonneg (by unfold epsBlue; grind only) (by grind only)
  have hBlue_fail : b ^ c.d2 * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.d1 < c.mu ^ c.d2 := by
    unfold KappaCert.d1 KappaCert.d2
    rw [Nat.mul_comm c.km c.wn, Nat.mul_comm c.km c.wd,
        rat_pow_mul b c.wn c.km, rat_pow_mul ((1 - epsBlue) * _) c.wd c.km,
        rat_pow_mul c.mu c.wn c.km, ← rat_mul_pow]
    have hpow_wd := rat_pow_lt_pow heps_nn heps_lt hwd1
    have hmul_b := rat_mul_lt_mul_left hpow_wd (rat_pow_pos hb0 c.wn)
    have hlt_mu : b ^ c.wn * ((1 - epsBlue) * phiApprox c.M c.p_star η) ^ c.wd < c.mu ^ c.wn :=
      sb_lt_of_lt_of_le hmul_b hBlue_le
    exact rat_pow_lt_pow
      (Rat.mul_nonneg (rat_pow_nonneg (by grind only) c.wn) (rat_pow_nonneg heps_nn c.wd))
      hlt_mu (by omega : 1 ≤ c.km)
  have hRed_gt : (c.r_lam + epsPiv) ^ c.d2 <
      (1 - b) ^ c.d2 * c.p_star ^ c.d1 * fApprox c.M (-(b * η) / (1 - b)) ^ c.d1 :=
    Classical.byContradiction fun hnot =>
      kappaCert_refutes_both_fail c hb0 hb1 hη hBlue_fail (by grind only)
  have hlam_lt_piv : c.lam ^ c.d1 < (c.r_lam + epsPiv) ^ c.d2 := by
    have h1 := c.lam_d1_le_rlam_d2
    have hepsP : 0 < epsPiv := by unfold epsPiv; grind only
    have h2 : c.r_lam ^ c.d2 < (c.r_lam + epsPiv) ^ c.d2 :=
      rat_pow_lt_pow (by grind only) (by grind only) (by unfold KappaCert.d2; exact Nat.mul_pos (by omega) (by omega))
    exact sb_lt_of_le_of_lt h1 h2
  have hp_pow : c.p_star ^ c.d1 ≤ c.p ^ c.d1 :=
    rat_pow_le_pow (by grind only) (by grind only) c.d1
  have hm_p := rat_mul_le_mul_right
    (rat_mul_le_mul_left hp_pow (rat_pow_nonneg (by grind only : 0 ≤ 1 - b) c.d2))
    (rat_pow_nonneg (fApprox_nonneg c.M (-(b * η) / (1 - b))) c.d1)
  have htot_km : (c.lam ^ c.wd) ^ c.km <
      ((1 - b) ^ c.wn * c.p ^ c.wd * fApprox c.M (-(b * η) / (1 - b)) ^ c.wd) ^ c.km := by
    have hraw := sb_lt_of_lt_of_le (sb_lt_trans hlam_lt_piv hRed_gt) hm_p
    unfold KappaCert.d1 KappaCert.d2 at hraw
    rw [Nat.mul_comm c.km c.wd, Nat.mul_comm c.km c.wn,
        rat_pow_mul c.lam c.wd c.km,
        rat_pow_mul (1 - b) c.wn c.km,
        rat_pow_mul c.p c.wd c.km,
        rat_pow_mul (fApprox c.M (-(b * η) / (1 - b))) c.wd c.km,
        ← rat_mul_pow ((1 - b) ^ c.wn) (c.p ^ c.wd) c.km,
        ← rat_mul_pow ((1 - b) ^ c.wn * c.p ^ c.wd) (fApprox c.M (-(b * η) / (1 - b)) ^ c.wd) c.km] at hraw
    exact hraw
  exact rat_lt_of_pow_lt_pow
    (rat_pow_nonneg (by grind only) c.wd)
    (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg (by grind only) c.wn)
      (rat_pow_nonneg (by grind only) c.wd))
      (rat_pow_nonneg (fApprox_nonneg c.M (-(b * η) / (1 - b))) c.wd))
    htot_km

/-- Evaluation of `IsBelowKappa` at `(b, η) = (mu, 0)`: `lam ^ wd < (1 - mu) ^ wn * p ^ wd`. -/
theorem isBelowKappa_lt_zero_eta {p mu : Rat} {wn wd : Nat} {lam : Rat}
    (hk : IsBelowKappa p mu wn wd lam) :
    lam ^ wd < (1 - mu) ^ wn * p ^ wd := by
  obtain ⟨hp0, hp1, hmu0, hmu1, _, _, _, M, hM1, hkap⟩ := hk
  have hf0 : fApprox M 0 = 1 := by
    unfold fApprox
    have h0 : 1 + (0 : Rat) / (M : Rat) = 1 := by grind only
    rw [h0, posPart_of_nonneg (by grind only), rat_one_pow]
  have hphi0 : phiApprox M p 0 = 1 := by
    unfold phiApprox
    have h1 : -(p * (0 : Rat)) / (1 - p) = 0 := by grind only
    rw [h1, hf0]; grind only
  have hcond : mu ^ wn * phiApprox M p 0 ^ wd ≤ mu ^ wn := by
    rw [hphi0, rat_one_pow, Rat.mul_one]; exact Rat.le_refl
  have hres := hkap mu 0 hmu0 hmu1 (by grind only) hcond
  have hneg0 : -(mu * (0 : Rat)) / (1 - mu) = 0 := by grind only
  rw [hneg0, hf0, rat_one_pow, Rat.mul_one] at hres
  exact hres

/-- Universal rational upper bound `fApprox M u * (1 - u) ≤ 1` for all `M ≥ 1` and `u ≤ 1` (`e^u ≤ 1 / (1 - u)`). -/
theorem fApprox_mul_one_sub_le_one {M : Nat} (hM : 1 ≤ M) {u : Rat} (hu : u ≤ 1) :
    fApprox M u * (1 - u) ≤ 1 := by
  unfold fApprox
  have h1mu : 0 ≤ 1 - u := by grind only
  by_cases hx : 0 ≤ 1 + u / (M : Rat)
  · rw [posPart_of_nonneg hx]
    have ham := am_gm_two_blocks (a := M) (b := 1) (by omega) hx h1mu
    rw [Rat.pow_one] at ham
    have hM_ne : (M : Rat) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hc1 : ((1 : Nat) : Rat) = 1 := by exact_mod_cast rfl
    have hcM1 : ((M + 1 : Nat) : Rat) = (M : Rat) + 1 := by exact_mod_cast rfl
    have hmean : ((M : Rat) * (1 + u / (M : Rat)) + (1 : Rat) * (1 - u)) / ((M + 1 : Nat) : Rat) = 1 := by
      rw [hcM1]
      have hM1_ne : (M : Rat) + 1 ≠ 0 := by
        have hM_nn : (0 : Rat) ≤ (M : Rat) := by exact_mod_cast Nat.zero_le M
        grind only
      grind only
    rw [hc1, hmean, rat_one_pow] at ham
    exact ham
  · rw [posPart_of_le_zero (by grind only), rat_zero_pow hM, Rat.zero_mul]
    grind only

/-- Universal rational upper bound `fApprox M (-z) * (1 + z) ≤ 1` for all `M ≥ 1` and `z ≥ 0` (`e^{-z} ≤ 1 / (1 + z)`). -/
theorem fApprox_neg_mul_one_add_le_one {M : Nat} (hM : 1 ≤ M) {z : Rat} (hz : 0 ≤ z) :
    fApprox M (-z) * (1 + z) ≤ 1 := by
  unfold fApprox
  have hM_pos : (0 : Rat) < (M : Rat) := by exact_mod_cast (by omega : 0 < M)
  have hM_ne : (M : Rat) ≠ 0 := by grind only
  by_cases hlt : z < (M : Rat)
  · have hMz_pos : 0 < (M : Rat) - z := by grind only
    have hMz_ne : (M : Rat) - z ≠ 0 := by grind only
    have hx_eq : 1 + (-z) / (M : Rat) = ((M : Rat) - z) / (M : Rat) := by grind only
    have hx_pos : 0 < 1 + (-z) / (M : Rat) := by rw [hx_eq]; exact rat_div_pos hMz_pos hM_pos
    rw [posPart_of_nonneg (by grind only)]
    let t := z / ((M : Rat) - z)
    have ht_nn : 0 ≤ t := rat_div_nonneg hz hMz_pos
    have hbern := bernoulli_rat (x := t) (by grind only) M
    have hMt_ge : z ≤ (M : Rat) * t := by
      dsimp only [t]
      have hmd : (M : Rat) * (z / ((M : Rat) - z)) = ((M : Rat) * z) / ((M : Rat) - z) := by grind only
      rw [hmd, rat_le_div_iff hMz_pos]
      have hm := rat_mul_le_mul_left (by grind only : (M : Rat) - z ≤ (M : Rat)) hz
      grind only
    have h1z_le : 1 + z ≤ (1 + t) ^ M := by grind only
    have hrec : (1 + (-z) / (M : Rat)) * (1 + t) = 1 := by
      rw [hx_eq]; dsimp only [t]; grind only
    have hprod1 : (1 + (-z) / (M : Rat)) ^ M * (1 + t) ^ M = 1 := by
      rw [← rat_mul_pow, hrec, rat_one_pow]
    have hm := rat_mul_le_mul_left h1z_le (rat_pow_nonneg (by grind only : 0 ≤ 1 + (-z) / (M : Rat)) M)
    rw [hprod1] at hm; exact hm
  · have hle0 : 1 + (-z) / (M : Rat) ≤ 0 := by
      have hd : (1 : Rat) ≤ z / (M : Rat) := (rat_le_div_iff hM_pos).mpr (by grind only)
      have hneg : (-z) / (M : Rat) = -(z / (M : Rat)) := by grind only
      grind only
    rw [posPart_of_le_zero hle0, rat_zero_pow hM, Rat.zero_mul]
    grind only

/-- Uniform rational upper bound on `phiApprox M p η` (`0 < p < 1`, `0 ≤ η < 1`, `1 ≤ M`), independent of `M`:
    `phiApprox M p η ≤ 1 + (p * η * η) / ((1 - η) * (1 - p + p * η))`. -/
theorem phiApprox_le_phiRatUpper {M : Nat} (hM : 1 ≤ M) {p η : Rat}
    (hp0 : 0 < p) (hp1 : p < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    phiApprox M p η ≤ 1 + (p * η * η) / ((1 - η) * (1 - p + p * η)) := by
  unfold phiApprox
  have h1mη : 0 < 1 - η := by grind only
  have h1mp : 0 < 1 - p := by grind only
  have hden2 : 0 < 1 - p + p * η := by
    have := Rat.mul_nonneg (by grind only : 0 ≤ p) hη0
    grind only
  have hf1 : fApprox M η ≤ 1 / (1 - η) := by
    rw [rat_le_div_iff h1mη]
    exact fApprox_mul_one_sub_le_one hM (by grind only)
  let z := (p * η) / (1 - p)
  have hz_nn : 0 ≤ z := rat_div_nonneg (Rat.mul_nonneg (by grind only) hη0) h1mp
  have harg : -(p * η) / (1 - p) = -z := by dsimp only [z]; grind only
  rw [harg]
  have h1pz_pos : 0 < 1 + z := by grind only
  have hf2 : fApprox M (-z) ≤ 1 / (1 + z) := by
    rw [rat_le_div_iff h1pz_pos]
    exact fApprox_neg_mul_one_add_le_one hM hz_nn
  have hm1 := rat_mul_le_mul_left hf1 (by grind only : 0 ≤ p)
  have hm2 := rat_mul_le_mul_left hf2 (by grind only : 0 ≤ 1 - p)
  have hid : p * (1 / (1 - η)) + (1 - p) * (1 / (1 + z)) =
      1 + (p * η * η) / ((1 - η) * (1 - p + p * η)) := by
    have h1mη_ne : 1 - η ≠ 0 := by grind only
    have h1mp_ne : 1 - p ≠ 0 := by grind only
    have hden2_ne : 1 - p + p * η ≠ 0 := by grind only
    have h1pz_ne : 1 + z ≠ 0 := by grind only
    have hterm2 : (1 - p) * (1 / (1 + z)) = ((1 - p) * (1 - p)) / (1 - p + p * η) := by
      apply sb_eq_of_mul_right hden2_ne
      apply sb_eq_of_mul_right h1pz_ne
      dsimp only [z]; grind only
    rw [hterm2]
    apply sb_eq_of_mul_right (by grind only : (1 - η) * (1 - p + p * η) ≠ 0)
    have hcan1 : (p * (1 / (1 - η))) * ((1 - η) * (1 - p + p * η)) = p * (1 - p + p * η) := by grind only
    have hcan2 : (((1 - p) * (1 - p)) / (1 - p + p * η)) * ((1 - η) * (1 - p + p * η)) =
        ((1 - p) * (1 - p)) * (1 - η) := by grind only
    have hcan3 : ((p * η * η) / ((1 - η) * (1 - p + p * η))) * ((1 - η) * (1 - p + p * η)) = p * η * η :=
      rat_div_mul_cancel (by grind only)
    grind only
  grind only

/-- **Quantitative Small-Weight $\sqrt{w}$ Instability (`kappa_small_weight_sqrt_loss`, Kim–Liu line 986):**
    Whenever `IsBelowKappa p mu wn wd lam` holds and a rational step `0 < η < 1` satisfies
    `(1 + (p * η * η) / ((1 - η) * (1 - p + p * η))) ^ wd ≤ 2 ^ wn` (i.e. `η ≍ √(wn / wd)`),
    evaluating at `b = mu / 2` forces the strict $\Theta(\sqrt{w})$ drop
    `lam * (1 + (mu * η) / (2 - mu)) < p`. -/
theorem kappa_small_weight_sqrt_loss {p mu : Rat} {wn wd : Nat} {lam η : Rat}
    (hk : IsBelowKappa p mu wn wd lam)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hphi_cap : (1 + (p * η * η) / ((1 - η) * (1 - p + p * η))) ^ wd ≤ (2 : Rat) ^ wn) :
    lam * (1 + (mu * η) / (2 - mu)) < p := by
  obtain ⟨hp0, hp1, hmu0, hmu1, _hlam0, _hwn1, _hwd1, M, hM1, hkap⟩ := hk
  let b := mu / 2
  have hb0 : 0 < b := rat_div_pos hmu0 (by grind only)
  have hb1 : b < 1 := by dsimp only [b]; grind only
  have hphi_up := phiApprox_le_phiRatUpper hM1 hp0 hp1 (by grind only) hη1
  have hphi_pow : phiApprox M p η ^ wd ≤ (2 : Rat) ^ wn :=
    Rat.le_trans (rat_pow_le_pow (phiApprox_nonneg M (by grind only) (by grind only) η) hphi_up wd) hphi_cap
  have hBlue_ok : b ^ wn * phiApprox M p η ^ wd ≤ mu ^ wn := by
    have hm := rat_mul_le_mul_left hphi_pow (rat_pow_nonneg (by grind only : 0 ≤ b) wn)
    have hb2 : b ^ wn * (2 : Rat) ^ wn = mu ^ wn := by
      rw [← rat_mul_pow b 2 wn]
      have hmul : b * 2 = mu := by dsimp only [b]; grind only
      rw [hmul]
    rw [hb2] at hm; exact hm
  have hRed := hkap b η hb0 hb1 (by grind only) hBlue_ok
  let z := (b * η) / (1 - b)
  have h1mb_pos : 0 < 1 - b := by grind only
  have hz_pos : 0 < z := rat_div_pos (Rat.mul_pos hb0 hη0) h1mb_pos
  have hz_eq : (mu * η) / (2 - mu) = z := by
    dsimp only [z, b]
    have h2m : 2 - mu ≠ 0 := by grind only
    have h1b : 1 - mu / 2 ≠ 0 := by grind only
    grind only
  rw [hz_eq]
  have harg : -(b * η) / (1 - b) = -z := by dsimp only [z]; grind only
  rw [harg] at hRed
  have h1pz_pos : 0 < 1 + z := by grind only
  have hf_le : fApprox M (-z) ≤ 1 / (1 + z) := by
    rw [rat_le_div_iff h1pz_pos]
    exact fApprox_neg_mul_one_add_le_one hM1 (by grind only)
  have h1mb_pow_le1 : (1 - b) ^ wn ≤ 1 := rat_pow_le_one (by grind only) (by grind only) wn
  have hfp_le : fApprox M (-z) ^ wd ≤ (1 / (1 + z)) ^ wd :=
    rat_pow_le_pow (fApprox_nonneg M (-z)) hf_le wd
  have hm1 := rat_mul_le_mul h1mb_pow_le1 (Rat.le_refl (a := p ^ wd))
    (rat_pow_nonneg (by grind only) wn) (rat_pow_nonneg (by grind only) wd)
  rw [Rat.one_mul] at hm1
  have hm2 := rat_mul_le_mul hm1 hfp_le
    (Rat.mul_nonneg (rat_pow_nonneg (by grind only) wn) (rat_pow_nonneg (by grind only) wd))
    (rat_pow_nonneg (rat_div_nonneg (by grind only) h1pz_pos) wd)
  have hlt_pow : lam ^ wd < (p * (1 / (1 + z))) ^ wd := by
    rw [rat_mul_pow]
    exact sb_lt_of_lt_of_le hRed hm2
  have hlt_base := rat_lt_of_pow_lt_pow (by grind only)
    (Rat.mul_nonneg (by grind only) (rat_div_nonneg (by grind only) h1pz_pos)) hlt_pow
  have hmul := rat_mul_lt_mul_right hlt_base h1pz_pos
  have hrhs : (p * (1 / (1 + z))) * (1 + z) = p := by
    have hne : 1 + z ≠ 0 := by grind only
    grind only
  rw [hrhs] at hmul; exact hmul

/-- Exact one-step recurrence relation of Theorem 6.3 (`IsTheorem63Step`, Kim–Liu Section 6.2). -/
def IsTheorem63Step (_r s : Nat) (S B T B' : Rat) : Prop :=
  ∃ (p mu lam h : Rat) (wn wd : Nat),
    IsBelowKappa p mu wn wd lam ∧
    (s : Rat) * p ≤ 1 ∧
    lam ≤ S ∧
    0 < h ∧
    (((s - 1 : Nat) : Rat)) * h ≤ mu ∧
    0 ≤ T ∧
    T ≤ 1 - (s : Rat) * p ∧
    T ^ (wn + wd) ≤ (S - lam) ^ wd * (mu - (((s - 1 : Nat) : Rat)) * h) ^ wn ∧
    1 < B' ∧
    B ^ wd ≤ B' ^ (wn + wd) * (lam ^ wd * (h ^ wn) ^ (s - 1))

/-- Inductive $s$-step iterated base chain of Theorem 6.3 starting from $(S_0, B_0) = (1, 1)$. -/
inductive Theorem63IteratedBase (r : Nat) : Nat → Rat → Rat → Prop where
  | base : Theorem63IteratedBase r 0 1 1
  | step {s : Nat} {S B T B' : Rat}
      (hsr : s + 1 ≤ r)
      (hprev : Theorem63IteratedBase r s S B)
      (hstep : IsTheorem63Step r (s + 1) S B T B') :
      Theorem63IteratedBase r (s + 1) T B'

/-- Every certified `KappaCert` step of `theorem_6_3_level_step` is an `IsTheorem63Step`. -/
theorem kappaCert_step_isTheorem63Step {r s : Nat} {S B T B' h : Rat} (c : KappaCert)
    (hsp : (s : Rat) * c.p ≤ 1)
    (hlamS : c.lam ≤ S)
    (hh0 : 0 < h)
    (hh_mu : (((s - 1 : Nat) : Rat)) * h ≤ c.mu)
    (hT0 : 0 ≤ T)
    (hTp : T ≤ 1 - (s : Rat) * c.p)
    (hTU : T ^ (c.wn + c.wd) ≤ (S - c.lam) ^ c.wd * (c.mu - (((s - 1 : Nat) : Rat)) * h) ^ c.wn)
    (hB'_gt1 : 1 < B')
    (hBB' : B ^ c.wd ≤ B' ^ (c.wn + c.wd) * (c.lam ^ c.wd * (h ^ c.wn) ^ (s - 1))) :
    IsTheorem63Step r s S B T B' :=
  ⟨c.p, c.mu, c.lam, h, c.wn, c.wd, kappaCert_isBelowKappa c,
   hsp, hlamS, hh0, hh_mu, hT0, hTp, hTU, hB'_gt1, hBB'⟩

/-- **Final-Step Macroscopic-Weight $r^r$ Barrier (`theorem_6_3_final_step_r_pow_r_barrier`, Kim–Liu line 986):**
    At the final step `s = r` of ANY Theorem 6.3 step `(S, B) → (0, B')`, for every fixed positive
    weight `w = wn / wd > 0`,
    `B ^ wd * ((r : Rat) ^ r) ^ (wn + wd) < ((r : Rat) ^ (r - 1)) ^ wd * B' ^ (wn + wd)`
    (equivalently `(B' / r^r)^(wn + wd) > (B / r^(r - 1))^wd`, so `B ≥ r^(r - 1)` forces `B' > r^r`). -/
theorem theorem_6_3_final_step_r_pow_r_barrier {r : Nat} (hr : 2 ≤ r)
    {_S B B' : Rat} (_hB_pos : 0 < B)
    {p mu lam h : Rat} {wn wd : Nat}
    (hkap : IsBelowKappa p mu wn wd lam)
    (hrp : (r : Rat) * p ≤ 1)
    (hh0 : 0 < h)
    (hh_mu : (((r - 1 : Nat) : Rat)) * h ≤ mu)
    (hB'_gt1 : 1 < B')
    (hBB' : B ^ wd ≤ B' ^ (wn + wd) * (lam ^ wd * (h ^ wn) ^ (r - 1))) :
    B ^ wd * ((r : Rat) ^ r) ^ (wn + wd) < ((r : Rat) ^ (r - 1)) ^ wd * B' ^ (wn + wd) ∧
    ((r : Rat) ^ (r - 1) ≤ B → (r : Rat) ^ r < B') := by
  obtain ⟨_hp0, _, _hmu0, hmu1, _hlam0, _hwn1, _hwd1⟩ := isBelowKappa_params hkap
  have hr_pos : (0 : Rat) < (r : Rat) := by exact_mod_cast (by omega : 0 < r)
  have hlam_lt := isBelowKappa_lt_zero_eta hkap
  clear hkap
  let vec : Fin r → Rat := fun i => if i.val = 0 then 1 - mu else h
  have hvec_nn : ∀ i, 0 ≤ vec i := by
    intro i; dsimp only [vec]; split <;> grind only
  have ham := am_gm_rat (by omega : 1 ≤ r) vec hvec_nn
  have hsp_r : 1 + (r - 1) = r := by omega
  have hprod_v : prodFinRat r vec = (1 - mu) * h ^ (r - 1) := by
    rw [prodFinRat_split_at 1 (r - 1) hsp_r]
    have hp1 : prodFinRat 1 (fun i : Fin 1 => vec ⟨i.val, by omega⟩) = 1 - mu := by
      simp [prodFinRat, vec]
    have hp2 : prodFinRat (r - 1) (fun j : Fin (r - 1) => vec ⟨1 + j.val, by omega⟩) = h ^ (r - 1) := by
      have hc : (fun j : Fin (r - 1) => vec ⟨1 + j.val, by omega⟩) = fun _ => h := by
        funext j; dsimp only [vec]; simp
      rw [hc, prodFinRat_const]
    rw [hp1, hp2]
  have hsum_v : sumFinRat r vec ≤ 1 := by
    rw [sumFinRat_split_at 1 (r - 1) hsp_r]
    have hs1 : sumFinRat 1 (fun i : Fin 1 => vec ⟨i.val, by omega⟩) = 1 - mu := by
      simp [sumFinRat, vec]; grind only
    have hs2 : sumFinRat (r - 1) (fun j : Fin (r - 1) => vec ⟨1 + j.val, by omega⟩) =
        (((r - 1 : Nat) : Rat)) * h := by
      have hc : (fun j : Fin (r - 1) => vec ⟨1 + j.val, by omega⟩) = fun _ => h := by
        funext j; dsimp only [vec]; simp
      rw [hc, sumFinRat_const]
    rw [hs1, hs2]; grind only
  rw [hprod_v] at ham
  have hsum_nn : 0 ≤ sumFinRat r vec := sumFinRat_nonneg hvec_nn
  have hmean_le : sumFinRat r vec / (r : Rat) ≤ 1 / (r : Rat) := rat_div_le_div_right hsum_v hr_pos
  have ham_r : (1 - mu) * h ^ (r - 1) ≤ (1 / (r : Rat)) ^ r :=
    Rat.le_trans ham (rat_pow_le_pow (rat_div_nonneg hsum_nn hr_pos) hmean_le r)
  have h1mr_wn : (1 - mu) ^ wn * (h ^ wn) ^ (r - 1) ≤ ((1 / (r : Rat)) ^ r) ^ wn := by
    rw [← rat_pow_mul h wn (r - 1), Nat.mul_comm wn (r - 1), rat_pow_mul h (r - 1) wn,
        ← rat_mul_pow (1 - mu) (h ^ (r - 1)) wn]
    exact rat_pow_le_pow (Rat.mul_nonneg (by grind only) (rat_pow_nonneg (sb_le_of_lt hh0) (r - 1))) ham_r wn
  have hp_le_inv : p ≤ 1 / (r : Rat) := (rat_le_div_iff hr_pos).mpr (by grind only)
  have hp_wd : p ^ wd ≤ (1 / (r : Rat)) ^ wd := rat_pow_le_pow (by grind only) hp_le_inv wd
  have hfac_lt : lam ^ wd * (h ^ wn) ^ (r - 1) < (1 / (r : Rat)) ^ wd * ((1 / (r : Rat)) ^ r) ^ wn := by
    have h1 := rat_mul_lt_mul_right hlam_lt (rat_pow_pos (rat_pow_pos hh0 wn) (r - 1))
    have h2 : ((1 - mu) ^ wn * p ^ wd) * (h ^ wn) ^ (r - 1) =
        p ^ wd * ((1 - mu) ^ wn * (h ^ wn) ^ (r - 1)) := by grind only
    rw [h2] at h1
    have h3 := rat_mul_le_mul hp_wd h1mr_wn
      (rat_pow_nonneg (by grind only) wd)
      (rat_pow_nonneg (rat_pow_nonneg (rat_div_nonneg (by grind only) hr_pos) r) wn)
    exact sb_lt_of_lt_of_le h1 h3
  have hB'_pow_pos : 0 < B' ^ (wn + wd) := rat_pow_pos (by grind only) _
  have hB_strict : B ^ wd < B' ^ (wn + wd) * ((1 / (r : Rat)) ^ wd * ((1 / (r : Rat)) ^ r) ^ wn) :=
    sb_lt_of_le_of_lt hBB' (rat_mul_lt_mul_left hfac_lt hB'_pow_pos)
  have hrr_pos : 0 < ((r : Rat) ^ r) ^ (wn + wd) := rat_pow_pos (rat_pow_pos hr_pos r) _
  have hmul_rr := rat_mul_lt_mul_right hB_strict hrr_pos
  have hrhs_cancel :
      (B' ^ (wn + wd) * ((1 / (r : Rat)) ^ wd * ((1 / (r : Rat)) ^ r) ^ wn)) *
        ((r : Rat) ^ r) ^ (wn + wd) =
      ((r : Rat) ^ (r - 1)) ^ wd * B' ^ (wn + wd) := by
    rw [Nat.add_comm wn wd, rat_pow_add ((r : Rat) ^ r) wd wn,
        rat_div_pow 1 (r : Rat) (by grind only) wd,
        rat_div_pow 1 (r : Rat) (by grind only) r,
        rat_div_pow (1 ^ r) ((r : Rat) ^ r) (by have := rat_pow_pos hr_pos r; grind only) wn,
        rat_one_pow, rat_one_pow, rat_one_pow]
    have hr_split : (r : Rat) ^ r = (r : Rat) * (r : Rat) ^ (r - 1) := by
      have h1 : (r : Rat) ^ (1 + (r - 1)) = (r : Rat) * (r : Rat) ^ (r - 1) := by
        rw [rat_pow_add, Rat.pow_one]
      rw [hsp_r] at h1; exact h1
    have hr_pow_wd : ((r : Rat) ^ r) ^ wd = (r : Rat) ^ wd * ((r : Rat) ^ (r - 1)) ^ wd := by
      conv => lhs; rw [hr_split]
      exact rat_mul_pow _ _ _
    rw [hr_pow_wd]
    have hrwd_ne : (r : Rat) ^ wd ≠ 0 := by have := rat_pow_pos hr_pos wd; grind only
    have hrrwn_ne : ((r : Rat) ^ r) ^ wn ≠ 0 := by
      have := rat_pow_pos (rat_pow_pos hr_pos r) wn; grind only
    grind only
  rw [hrhs_cancel] at hmul_rr
  refine ⟨hmul_rr, ?_⟩
  intro hB_ge
  have hBp_ge : ((r : Rat) ^ (r - 1)) ^ wd ≤ B ^ wd :=
    rat_pow_le_pow (rat_pow_nonneg (sb_le_of_lt hr_pos) (r - 1)) hB_ge wd
  have hm := rat_mul_le_mul_right hBp_ge
    (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hr_pos) r) (wn + wd))
  have hlt2 := sb_lt_of_le_of_lt hm hmul_rr
  have hpow_lt : ((r : Rat) ^ r) ^ (wn + wd) < B' ^ (wn + wd) := by
    apply rat_lt_of_mul_lt_mul_left
      (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hr_pos) (r - 1)) wd)
    grind only
  exact rat_lt_of_pow_lt_pow (rat_pow_nonneg (sb_le_of_lt hr_pos) r) (by grind only) hpow_lt

/-! ### Vanishing-Weight Limit Approaching $r^r$ for All $r \ge 2$ (`theorem_6_3_iterated_infimum_le_r_pow_r`) -/

private theorem phiApprox_two_lower {p η : Rat} (_hp0 : 0 < p) (hp1 : p < 1) (hη : 0 ≤ η) :
    (p * η ≤ 2 * (1 - p) →
      phiApprox 2 p η = 1 + (p / (4 * (1 - p))) * (η * η)) ∧
    (2 * (1 - p) ≤ p * η →
      1 + η / 2 ≤ phiApprox 2 p η) := by
  have h1mp_pos : 0 < 1 - p := by grind only
  have h1mp_ne : 1 - p ≠ 0 := by grind only
  have h1_nn : 0 ≤ 1 + η / ((2 : Nat) : Rat) := by
    have hc2 : ((2 : Nat) : Rat) = 2 := by exact_mod_cast rfl
    rw [hc2]; grind only
  refine ⟨?_, ?_⟩
  · intro hsmall
    unfold phiApprox fApprox
    have hc2 : ((2 : Nat) : Rat) = 2 := by exact_mod_cast rfl
    have h2_nn : 0 ≤ 1 + (-(p * η) / (1 - p)) / ((2 : Nat) : Rat) := by
      rw [hc2]
      have hd : (p * η) / (2 * (1 - p)) ≤ 1 := (rat_div_le_iff (by grind only)).mpr (by grind only)
      have heq : (-(p * η) / (1 - p)) / 2 = -((p * η) / (2 * (1 - p))) := by grind only
      grind only
    rw [posPart_of_nonneg h1_nn, posPart_of_nonneg h2_nn, hc2]
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    grind only
  · intro hlarge
    unfold phiApprox fApprox
    have hc2 : ((2 : Nat) : Rat) = 2 := by exact_mod_cast rfl
    have h2_term_nn : 0 ≤ (1 - p) * posPart (1 + (-(p * η) / (1 - p)) / ((2 : Nat) : Rat)) ^ 2 :=
      Rat.mul_nonneg (by grind only) (rat_pow_nonneg (posPart_nonneg _) 2)
    rw [posPart_of_nonneg h1_nn, hc2]
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    have hp_ge1 : 1 ≤ p * (1 + η / 2) := by
      have hm : 2 ≤ 2 * p + p * η := by grind only
      grind only
    have hm := rat_mul_le_mul_right hp_ge1 (by grind only : 0 ≤ 1 + η / 2)
    have hassoc : (p * (1 + η / 2)) * (1 + η / 2) = p * ((1 + η / 2) * (1 + η / 2)) := by grind only
    rw [hassoc] at hm
    grind only

/-- Small-weight `M = 2` certificate-free `IsBelowKappa` constructor: for any `0 < p < 1`,
    `0 < mu < 1`, and `0 < δ ≤ 1 / 4`, choosing `W` large enough ensures
    `IsBelowKappa p mu 1 W (p * (1 - δ / 2))`. -/
theorem isBelowKappa_small_weight_exists {p mu δ : Rat}
    (hp0 : 0 < p) (hp1 : p < 1) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ (1 : Rat) / 4) :
    ∃ W0 : Nat, 1 ≤ W0 ∧
      ∀ {W : Nat}, W0 ≤ W →
        IsBelowKappa p mu 1 W (p * (1 - δ / 2)) := by
  let cp := p / (4 * (1 - p))
  have h1mp_pos : 0 < 1 - p := by grind only
  have hcp_pos : 0 < cp := rat_div_pos hp0 (by grind only)
  let c1mb := 1 - mu
  have hc1mb_pos : 0 < c1mb := by dsimp only [c1mb]; grind only
  let req_rat := (16 : Rat) / (cp * (c1mb * c1mb) * (δ * δ)) + (8 : Rat) / (c1mb * δ) + 2
  obtain ⟨W0, hW0_gt⟩ := rat_exists_nat_gt req_rat
  have hden1_pos : 0 < cp * (c1mb * c1mb) * (δ * δ) :=
    Rat.mul_pos (Rat.mul_pos hcp_pos (Rat.mul_pos hc1mb_pos hc1mb_pos)) (Rat.mul_pos hδ0 hδ0)
  have hden2_pos : 0 < c1mb * δ := Rat.mul_pos hc1mb_pos hδ0
  have hreq_ge2 : (2 : Rat) ≤ req_rat := by
    dsimp only [req_rat]
    have h1 := rat_div_nonneg (by grind only : (0 : Rat) ≤ 16) hden1_pos
    have h2 := rat_div_nonneg (by grind only : (0 : Rat) ≤ 8) hden2_pos
    grind only
  have hW0_ge1 : 1 ≤ W0 := by
    have hgt2 : (2 : Rat) < (W0 : Rat) := sb_lt_of_le_of_lt hreq_ge2 hW0_gt
    have hn : 2 < W0 := by exact_mod_cast hgt2
    omega
  refine ⟨W0, hW0_ge1, ?_⟩
  intro W hW
  have hW1 : 1 ≤ W := by omega
  have hW_rat : req_rat ≤ (W : Rat) := by
    have hle : (W0 : Rat) ≤ (W : Rat) := by exact_mod_cast hW
    exact Rat.le_trans (by grind only) hle
  have hW_pos : (0 : Rat) < (W : Rat) := by exact_mod_cast (by omega : 0 < W)
  have hlam_pos : 0 < p * (1 - δ / 2) := Rat.mul_pos hp0 (by grind only)
  refine ⟨hp0, hp1, hmu0, hmu1, hlam_pos, Nat.le_refl 1, hW1, 2, by decide, ?_⟩
  intro b η hb0 hb1 hη hBlue
  rw [Rat.pow_one, Rat.pow_one] at hBlue
  rw [Rat.pow_one]
  have hphi_ge1 : 1 ≤ phiApprox 2 p η := phi_fApprox_ge_one (by decide) (by grind only) hp1 η
  have hphiW_ge1 : 1 ≤ phiApprox 2 p η ^ W := by
    have hp := rat_pow_le_pow (by grind only) hphi_ge1 W
    rw [rat_one_pow] at hp; exact hp
  have hb_le_mu : b ≤ mu := by
    have hm := rat_mul_le_mul_left hphiW_ge1 (by grind only : 0 ≤ b)
    grind only
  have h1mb_ge : c1mb ≤ 1 - b := by dsimp only [c1mb]; grind only
  have h1mb_pos : 0 < 1 - b := by grind only
  obtain ⟨hcaseA, hcaseB⟩ := phiApprox_two_lower hp0 hp1 hη
  have hratio_le : (b * η) / (1 - b) ≤ δ / 4 := by
    rw [rat_div_le_iff h1mb_pos]
    have hrhs_ge : (δ / 4) * c1mb ≤ (δ / 4) * (1 - b) :=
      rat_mul_le_mul_left h1mb_ge (by grind only)
    suffices hbη_le : b * η ≤ (δ / 4) * c1mb from Rat.le_trans hbη_le hrhs_ge
    by_cases hsmall : p * η ≤ 2 * (1 - p)
    · rw [hcaseA hsmall] at hBlue
      have hcp_eq : p / (4 * (1 - p)) = cp := rfl
      rw [hcp_eq] at hBlue
      have hbern := bernoulli_rat (x := cp * (η * η))
        (by have := Rat.mul_nonneg (by grind only : 0 ≤ cp) (Rat.mul_nonneg hη hη); grind only) W
      have hm1 := rat_mul_le_mul_left hbern (by grind only : 0 ≤ b)
      have hbW_lt1 : b * (1 + (W : Rat) * (cp * (η * η))) < 1 :=
        sb_lt_of_le_of_lt (Rat.le_trans hm1 hBlue) hmu1
      have hprod_lt1 : (W : Rat) * cp * (b * (η * η)) < 1 := by grind only
      have hbsq_lt1 : ((W : Rat) * cp) * ((b * η) * (b * η)) < 1 := by
        have h1 : (W : Rat) * cp * ((b * η) * (b * η)) =
            b * ((W : Rat) * cp * (b * (η * η))) := by grind only
        rw [h1]
        have hm2 := rat_mul_le_mul_left (by grind only : (W : Rat) * cp * (b * (η * η)) ≤ 1) (by grind only : 0 ≤ b)
        grind only
      have hW_b1 : (16 : Rat) / (cp * (c1mb * c1mb) * (δ * δ)) ≤ (W : Rat) := by
        dsimp only [req_rat] at hW_rat
        have := rat_div_nonneg (by grind only : (0 : Rat) ≤ 8) hden2_pos
        grind only
      have hW_mul1 : (16 : Rat) ≤ (W : Rat) * (cp * (c1mb * c1mb) * (δ * δ)) :=
        (rat_div_le_iff hden1_pos).mp hW_b1
      have hsq_bound : (b * η) * (b * η) ≤ ((δ / 4) * c1mb) * ((δ / 4) * c1mb) := by
        apply rat_le_of_mul_le_mul_left (Rat.mul_pos hW_pos hcp_pos)
        have hEq : ((W : Rat) * cp) * (((δ / 4) * c1mb) * ((δ / 4) * c1mb)) =
            ((W : Rat) * (cp * (c1mb * c1mb) * (δ * δ))) / 16 := by grind only
        rw [hEq]
        have hge1 : (1 : Rat) ≤ ((W : Rat) * (cp * (c1mb * c1mb) * (δ * δ))) / 16 :=
          (rat_le_div_iff (by grind only)).mpr (by grind only)
        grind only
      exact Classical.byContradiction fun hgt => by
        have hlt_r : (δ / 4) * c1mb < b * η := by grind only
        have hnn_r : 0 ≤ (δ / 4) * c1mb := Rat.mul_nonneg (by grind only) (by grind only)
        have hsq_gt := rat_mul_lt_mul_left hlt_r (by grind only : 0 < b * η)
        have hsq_gt2 := rat_mul_le_mul_right (by grind only : (δ / 4) * c1mb ≤ b * η) hnn_r
        grind only
    · have hlarge : 2 * (1 - p) ≤ p * η := by grind only
      have hphi_lin := hcaseB hlarge
      have hpW := rat_pow_le_pow (by grind only : 0 ≤ 1 + η / 2) hphi_lin W
      have hbern := bernoulli_rat (x := η / 2) (by grind only) W
      have hm1 := rat_mul_le_mul_left (Rat.le_trans hbern hpW) (by grind only : 0 ≤ b)
      have hlt1 : b * (1 + (W : Rat) * (η / 2)) < 1 :=
        sb_lt_of_le_of_lt (Rat.le_trans hm1 hBlue) hmu1
      have hbη_lt : (W : Rat) * (b * η) ≤ 2 := by grind only
      have hW_b2 : (8 : Rat) / (c1mb * δ) ≤ (W : Rat) := by
        dsimp only [req_rat] at hW_rat
        have := rat_div_nonneg (by grind only : (0 : Rat) ≤ 16) hden1_pos
        grind only
      have hW_mul2 : (8 : Rat) ≤ (W : Rat) * (c1mb * δ) := (rat_div_le_iff hden2_pos).mp hW_b2
      apply rat_le_of_mul_le_mul_left hW_pos
      have hrhs_eq : (W : Rat) * ((δ / 4) * c1mb) = ((W : Rat) * (c1mb * δ)) / 4 := by grind only
      rw [hrhs_eq]
      grind only
  have hf_ge : 1 - δ / 4 ≤ fApprox 2 (-(b * η) / (1 - b)) := by
    have h1 := fApprox_ge_one_add (m := 2) (by decide) (-(b * η) / (1 - b))
    have hneg : -(b * η) / (1 - b) = -((b * η) / (1 - b)) := by grind only
    grind only
  have h1mb_pow_ge : (1 - δ / 4) ^ W ≤ 1 - b := by
    have h1md_pos : 0 < 1 - δ / 4 := by grind only
    have hrec_ge : 1 + δ / 4 ≤ 1 / (1 - δ / 4) := by
      rw [rat_le_div_iff h1md_pos]
      have hsq : 0 ≤ (δ / 4) * (δ / 4) := Rat.mul_nonneg (by grind only) (by grind only)
      grind only
    have hbern := bernoulli_rat (x := δ / 4) (by grind only) W
    have hpow_rec := Rat.le_trans hbern (rat_pow_le_pow (by grind only) hrec_ge W)
    have hW_b3 : (8 : Rat) / (c1mb * δ) ≤ (W : Rat) := by
      dsimp only [req_rat] at hW_rat
      have := rat_div_nonneg (by grind only : (0 : Rat) ≤ 16) hden1_pos
      grind only
    have hW_mul3 : (8 : Rat) ≤ (W : Rat) * (c1mb * δ) := (rat_div_le_iff hden2_pos).mp hW_b3
    have hc_inv : 1 / c1mb ≤ 1 + (W : Rat) * (δ / 4) := by
      rw [rat_div_le_iff hc1mb_pos]
      have hprod : (W : Rat) * (δ / 4) * c1mb = ((W : Rat) * (c1mb * δ)) / 4 := by grind only
      grind only
    have htot_rec : 1 / c1mb ≤ (1 / (1 - δ / 4)) ^ W := Rat.le_trans hc_inv hpow_rec
    rw [rat_div_pow 1 (1 - δ / 4) (by grind only) W, rat_one_pow] at htot_rec
    have h1mdp_pos : 0 < (1 - δ / 4) ^ W := rat_pow_pos h1md_pos W
    have hm1 := (rat_le_div_iff h1mdp_pos).mp htot_rec
    have hm2 : (1 - δ / 4) ^ W ≤ c1mb := by
      have hcan : (1 / c1mb) * c1mb = 1 := rat_div_mul_cancel (by grind only)
      have hm_c := rat_mul_le_mul_right hm1 (by grind only : 0 ≤ c1mb)
      have hassoc : ((1 / c1mb) * (1 - δ / 4) ^ W) * c1mb = ((1 / c1mb) * c1mb) * (1 - δ / 4) ^ W := by
        grind only
      rw [hassoc, hcan, Rat.one_mul, Rat.one_mul] at hm_c
      exact hm_c
    exact Rat.le_trans hm2 h1mb_ge
  have hfW_ge : (1 - δ / 4) ^ W ≤ fApprox 2 (-(b * η) / (1 - b)) ^ W :=
    rat_pow_le_pow (by grind only) hf_ge W
  have hrhs_ge : ((1 - δ / 4) * p * (1 - δ / 4)) ^ W ≤
      (1 - b) * p ^ W * fApprox 2 (-(b * η) / (1 - b)) ^ W := by
    rw [rat_mul_pow, rat_mul_pow]
    have hm1 := rat_mul_le_mul_right h1mb_pow_ge (rat_pow_nonneg (by grind only : 0 ≤ p) W)
    exact rat_mul_le_mul hm1 hfW_ge
      (Rat.mul_nonneg (rat_pow_nonneg (by grind only) W) (rat_pow_nonneg (by grind only) W))
      (rat_pow_nonneg (fApprox_nonneg 2 _) W)
  have hstrict_base : p * (1 - δ / 2) < (1 - δ / 4) * p * (1 - δ / 4) := by
    have hsq_pos : 0 < (δ / 4) * (δ / 4) := Rat.mul_pos (by grind only) (by grind only)
    have h1 : 1 - δ / 2 < (1 - δ / 4) * (1 - δ / 4) := by grind only
    have hm := rat_mul_lt_mul_left h1 hp0
    grind only
  exact sb_lt_of_lt_of_le
    (rat_pow_lt_pow (by grind only) hstrict_base hW1)
    hrhs_ge

/-- Direct Erdős–Szekeres proof of `LevelAdmissible r r 0 ((r : Rat) ^ r)` (and hence for any `B_r ≥ r^r`). -/
theorem erdos_szekeres_level_r_r_pow_r {r : Nat} (hr : 2 ≤ r) :
    LevelAdmissible r r 0 ((r : Rat) ^ r) := by
  have hr_pos : (0 : Rat) < (r : Rat) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge1 : (1 : Rat) ≤ (r : Rat) := by exact_mod_cast (by omega : 1 ≤ r)
  have hrr_ge1 : (1 : Rat) ≤ (r : Rat) ^ r := by
    have hp := rat_pow_le_pow (by grind only) hr_ge1 r
    rw [rat_one_pow] at hp; exact hp
  refine ⟨Nat.le_refl r, Rat.le_refl, by grind only, hrr_ge1, 1, Rat.le_refl, ?_⟩
  intro N k _a _L hk _ _ _ hN col
  have hsub_z : r - r = 0 := Nat.sub_self r
  have hprod0 : prodFinRat (r - r) (fun i => _L i ^ _a i) = 1 := by
    have h0 : ∀ (n : Nat), n = 0 → ∀ (f : Fin n → Rat), prodFinRat n f = 1 := by
      intro n hn; subst hn; intro _; rfl
    exact h0 (r - r) hsub_z _
  rw [hprod0, Rat.one_mul, Rat.mul_one] at hN
  let a_r : Fin r → Nat := fun _ => k
  let L_r : Fin r → Rat := fun _ => 1 / (r : Rat)
  have hL_pos : ∀ i : Fin r, 0 < L_r i := fun _ => rat_div_pos (by grind only) hr_pos
  have hL_sum : sumFinRat r L_r ≤ 1 := by
    dsimp only [L_r]; rw [sumFinRat_const]
    have hr_ne : (r : Rat) ≠ 0 := by grind only
    grind only
  have hprod_es : (1 : Rat) ≤ (N : Rat) * prodFinRat r (fun i => L_r i ^ (a_r i - 1)) := by
    dsimp only [L_r, a_r]
    rw [prodFinRat_const]
    have hinv_le1 : 1 / (r : Rat) ≤ 1 := (rat_div_le_iff hr_pos).mpr (by grind only)
    have hanti : (1 / (r : Rat)) ^ k ≤ (1 / (r : Rat)) ^ (k - 1) :=
      rat_pow_anti_exp (rat_div_nonneg (by grind only) hr_pos) hinv_le1 (by omega)
    have hp_r := rat_pow_le_pow (rat_pow_nonneg (rat_div_nonneg (by grind only) hr_pos) k) hanti r
    have hlhs_eq : (N : Rat) * ((1 / (r : Rat)) ^ k) ^ r = (N : Rat) / ((r : Rat) ^ r) ^ k := by
      rw [← rat_pow_mul (1 / (r : Rat)) k r, Nat.mul_comm k r, rat_pow_mul (1 / (r : Rat)) r k,
          rat_div_pow 1 (r : Rat) (by grind only) r,
          rat_div_pow (1 ^ r) ((r : Rat) ^ r) (by have := rat_pow_pos hr_pos r; grind only) k,
          rat_one_pow, rat_one_pow]
      grind only
    have h1_le_lhs : 1 ≤ (N : Rat) * ((1 / (r : Rat)) ^ k) ^ r := by
      rw [hlhs_eq, rat_le_div_iff (rat_pow_pos (rat_pow_pos hr_pos r) k), Rat.one_mul]
      exact hN
    exact Rat.le_trans h1_le_lhs (rat_mul_le_mul_left hp_r (by exact_mod_cast Nat.zero_le N))
  obtain ⟨i_win, hcl⟩ := erdos_szekeres_multicolor hr a_r (fun _ => hk) L_r hL_pos hL_sum hprod_es col
  refine ⟨i_win, ?_⟩
  have htgt : levelTarget r r _a k i_win = k := by
    unfold levelTarget
    simp [Nat.sub_self]
  rw [htgt]; exact hcl

private theorem pow_one_add_le_shift_pow_mul {T x : Rat} {W : Nat}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hx : 0 < x)
    (hWx2 : 1 ≤ (W : Rat) * (x * x)) :
    T ^ (1 + W) ≤ (T + x) ^ W * x := by
  by_cases hTz : T = 0
  · subst hTz
    rw [rat_zero_pow (by omega : 1 ≤ 1 + W)]
    exact Rat.mul_nonneg (rat_pow_nonneg (by grind only) W) (by grind only)
  · have hT_pos : 0 < T := by grind only
    have hT_ne : T ≠ 0 := by grind only
    have hx_le_div : 1 + x ≤ (T + x) / T := by
      rw [rat_le_div_iff hT_pos]
      have hm := rat_mul_le_mul_left hT1 (by grind only : 0 ≤ x)
      grind only
    have hbern := bernoulli_rat (x := x) (by grind only) W
    have hpow_ge : (W : Rat) * x ≤ ((T + x) / T) ^ W :=
      Rat.le_trans (by grind only) (Rat.le_trans hbern (rat_pow_le_pow (by grind only) hx_le_div W))
    rw [rat_div_pow (T + x) T hT_ne W] at hpow_ge
    have hTW_pos : 0 < T ^ W := rat_pow_pos hT_pos W
    have hm1 := (rat_le_div_iff hTW_pos).mp hpow_ge
    have hm2 := rat_mul_le_mul_right hm1 (by grind only : 0 ≤ x)
    have hlhs_eq : (((W : Rat) * x) * T ^ W) * x = T ^ W * ((W : Rat) * (x * x)) := by grind only
    rw [hlhs_eq] at hm2
    have hTW_le : T ^ (1 + W) ≤ T ^ W * ((W : Rat) * (x * x)) := by
      rw [Nat.add_comm 1 W, Rat.pow_succ]
      have h1 : T ^ W * T ≤ T ^ W * 1 := rat_mul_le_mul_left hT1 (by grind only)
      have h2 : T ^ W * 1 ≤ T ^ W * ((W : Rat) * (x * x)) :=
        rat_mul_le_mul_left hWx2 (by grind only)
      exact Rat.le_trans h1 h2
    exact Rat.le_trans hTW_le hm2

/-- **Complete Vanishing-Weight Resolution of Open Problem 1 (`theorem_6_3_iterated_infimum_le_r_pow_r`, Kim–Liu line 986):**
    For **every** number of colors `r ≥ 2` and **every** rational tolerance `ε > 0`, iterating the
    genuine Theorem 6.3 recurrence `r` times from `(1, 1)` with vanishing rational weights
    `wn = 1, wd = W` produces an explicit base `B_r ≤ ((1 + ε) * r) ^ r` satisfying BOTH
    `Theorem63IteratedBase r r 0 B_r` and `LevelAdmissible r r 0 B_r`. -/
theorem theorem_6_3_iterated_infimum_le_r_pow_r {r : Nat} (hr : 2 ≤ r)
    {ε : Rat} (hε : 0 < ε) :
    ∃ B_r : Rat,
      B_r ≤ ((1 + ε) * (r : Rat)) ^ r ∧
      Theorem63IteratedBase r r 0 B_r ∧
      LevelAdmissible r r 0 B_r := by
  have hr_pos : (0 : Rat) < (r : Rat) := by exact_mod_cast (by omega : 0 < r)
  have hr_ne : (r : Rat) ≠ 0 := by grind only
  have hr2 : (2 : Rat) ≤ (r : Rat) := by exact_mod_cast hr
  obtain ⟨δ, hδ0, hδ_le_8, hδ_le_eps⟩ :=
    rat_min_exists ((1 : Rat) / 8) (ε / (1 + ε)) (by grind only) (rat_div_pos hε (by grind only))
  have h1mδ_pos : 0 < 1 - δ := by grind only
  have h1mδ_ne : 1 - δ ≠ 0 := by grind only
  let p := (1 - δ / 2) / (r : Rat)
  let mu := ((r : Rat) - 1) / (r : Rat)
  have hp0 : 0 < p := rat_div_pos (by grind only) hr_pos
  have hp1 : p < 1 := (rat_div_lt_iff hr_pos).mpr (by grind only)
  have hmu0 : 0 < mu := rat_div_pos (by grind only) hr_pos
  have hmu1 : mu < 1 := (rat_div_lt_iff hr_pos).mpr (by grind only)
  let δ_kap := δ / (1 - δ / 2)
  have hδk0 : 0 < δ_kap := rat_div_pos hδ0 (by grind only)
  have hδk_le : δ_kap ≤ (1 : Rat) / 4 := (rat_div_le_iff (by grind only)).mpr (by grind only)
  obtain ⟨W0, hW0_1, hkap_fn⟩ :=
    isBelowKappa_small_weight_exists hp0 hp1 hmu0 hmu1 hδk0 hδk_le
  let lam := p * (1 - δ_kap / 2)
  have hlam_eq : lam = (1 - δ) / (r : Rat) := by
    dsimp only [lam, p, δ_kap]
    have h1md2 : 1 - δ / 2 ≠ 0 := by grind only
    grind only
  have hlam_pos : 0 < lam := by rw [hlam_eq]; exact rat_div_pos h1mδ_pos hr_pos
  let x := (δ / 2) / (r : Rat)
  have hx_pos : 0 < x := rat_div_pos (by grind only) hr_pos
  have hxx_pos : 0 < x * x := Rat.mul_pos hx_pos hx_pos
  obtain ⟨W1, hW1_gt⟩ := rat_exists_nat_gt (1 / (x * x))
  let W := W0 + W1
  have hW_ge_W0 : W0 ≤ W := by omega
  have hW1_le_W : (W1 : Rat) ≤ (W : Rat) := by exact_mod_cast (by omega : W1 ≤ W)
  have hWx2 : 1 ≤ (W : Rat) * (x * x) := by
    have hdiv : 1 / (x * x) ≤ (W : Rat) := Rat.le_trans (by grind only) hW1_le_W
    exact (rat_div_le_iff hxx_pos).mp hdiv
  have hkap : IsBelowKappa p mu 1 W lam := hkap_fn hW_ge_W0
  let q := (r : Rat) / (1 - δ)
  have hq_gt1 : 1 < q := by
    dsimp only [q]; rw [rat_lt_div_iff h1mδ_pos]; grind only
  have hq_pos : 0 < q := by grind only
  have hqlam : q * lam = 1 := by
    dsimp only [q]; rw [hlam_eq]; grind only
  let S_seq : Nat → Rat := fun s => if s < r then 1 - (s : Rat) * p else 0
  let B_seq : Nat → Rat := fun s => q ^ s
  have hchain : ∀ s : Nat, s ≤ r → Theorem63IteratedBase r s (S_seq s) (B_seq s) := by
    intro s
    induction s with
    | zero =>
      intro _
      have hS0 : S_seq 0 = 1 := by
        dsimp only [S_seq]
        have h0r : 0 < r := by omega
        have hc0 : ((0 : Nat) : Rat) = 0 := by exact_mod_cast rfl
        simp only [h0r, ↓reduceIte, hc0]
        grind only
      have hB0 : B_seq 0 = 1 := by dsimp only [B_seq]; exact Rat.pow_zero q
      rw [hS0, hB0]
      exact Theorem63IteratedBase.base
    | succ s ih =>
      intro hsr
      have hs_lt : s < r := by omega
      have hprev := ih (by omega)
      refine Theorem63IteratedBase.step hsr hprev ?_
      refine ⟨p, mu, lam, lam, 1, W, hkap, ?_, ?_, hlam_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `(s + 1) * p ≤ 1`
        clear hkap hkap_fn
        have hs1_le : ((s + 1 : Nat) : Rat) ≤ (r : Rat) := by exact_mod_cast hsr
        have hm := rat_mul_le_mul_right hs1_le (by grind only : 0 ≤ p)
        have hrp : (r : Rat) * p = 1 - δ / 2 := by dsimp only [p]; grind only
        grind only
      · -- `lam ≤ S_seq s`
        clear hkap hkap_fn
        dsimp only [S_seq]; simp only [hs_lt, ↓reduceIte]
        have hs_le : (s : Rat) ≤ (r : Rat) - 1 := by
          have h1 : ((s + 1 : Nat) : Rat) ≤ (r : Rat) := by exact_mod_cast hsr
          have hc : ((s + 1 : Nat) : Rat) = (s : Rat) + 1 := by exact_mod_cast rfl
          grind only
        have hm := rat_mul_le_mul_right hs_le (by grind only : 0 ≤ p)
        have hr1p : ((r : Rat) - 1) * p + lam ≤ 1 := by
          apply rat_le_of_mul_le_mul_right hr_pos
          dsimp only [p]; rw [hlam_eq]
          have hid : (((r : Rat) - 1) * ((1 - δ / 2) / (r : Rat)) + (1 - δ) / (r : Rat)) * (r : Rat) =
              1 * (r : Rat) - ((r : Rat) + 1) * (δ / 2) := by grind only
          have hmul_δ : 0 ≤ ((r : Rat) + 1) * (δ / 2) :=
            Rat.mul_nonneg (by grind only) (by grind only)
          rw [hid]; grind only
        grind only
      · -- `((s + 1 - 1 : Nat) : Rat) * lam ≤ mu`
        clear hkap hkap_fn
        have hsub : s + 1 - 1 = s := by omega
        rw [hsub]
        have hs_le : (s : Rat) ≤ (r : Rat) - 1 := by
          have h1 : ((s + 1 : Nat) : Rat) ≤ (r : Rat) := by exact_mod_cast hsr
          have hc : ((s + 1 : Nat) : Rat) = (s : Rat) + 1 := by exact_mod_cast rfl
          grind only
        have hm := rat_mul_le_mul_right hs_le (by grind only : 0 ≤ lam)
        have hr1_lam : ((r : Rat) - 1) * lam ≤ mu := by
          rw [hlam_eq]; dsimp only [mu]
          apply rat_le_of_mul_le_mul_right hr_pos
          have hid1 : (((r : Rat) - 1) * ((1 - δ) / (r : Rat))) * (r : Rat) =
              ((r : Rat) - 1) - ((r : Rat) - 1) * δ := by grind only
          have hid2 : (((r : Rat) - 1) / (r : Rat)) * (r : Rat) = (r : Rat) - 1 := by grind only
          have hd_nn : 0 ≤ ((r : Rat) - 1) * δ := Rat.mul_nonneg (by grind only) (by grind only)
          rw [hid1, hid2]; grind only
        exact Rat.le_trans hm hr1_lam
      · -- `0 ≤ S_seq (s + 1)`
        clear hkap hkap_fn
        dsimp only [S_seq]
        by_cases hlt1 : s + 1 < r
        · simp only [hlt1, ↓reduceIte]
          have hs1_le : ((s + 1 : Nat) : Rat) ≤ (r : Rat) := by exact_mod_cast hsr
          have hm := rat_mul_le_mul_right hs1_le (by grind only : 0 ≤ p)
          have hrp : (r : Rat) * p = 1 - δ / 2 := by dsimp only [p]; grind only
          grind only
        · simp [hlt1]
      · -- `S_seq (s + 1) ≤ 1 - (s + 1) * p`
        clear hkap hkap_fn
        dsimp only [S_seq]
        by_cases hlt1 : s + 1 < r
        · simp only [hlt1, ↓reduceIte]; exact Rat.le_refl
        · simp only [hlt1, ↓reduceIte]
          have hs1_le : ((s + 1 : Nat) : Rat) ≤ (r : Rat) := by exact_mod_cast hsr
          have hm := rat_mul_le_mul_right hs1_le (by grind only : 0 ≤ p)
          have hrp : (r : Rat) * p = 1 - δ / 2 := by dsimp only [p]; grind only
          grind only
      · -- `S_seq (s + 1) ^ (1 + W) ≤ (S_seq s - lam) ^ W * (mu - s * lam) ^ 1`
        clear hkap hkap_fn
        have hsub : s + 1 - 1 = s := by omega
        rw [hsub, Rat.pow_one]
        have hT0 : 0 ≤ S_seq (s + 1) := by
          dsimp only [S_seq]
          by_cases hlt1 : s + 1 < r
          · simp only [hlt1, ↓reduceIte]
            have hs1_le : ((s + 1 : Nat) : Rat) ≤ (r : Rat) := by exact_mod_cast hsr
            have hm := rat_mul_le_mul_right hs1_le (by grind only : 0 ≤ p)
            have hrp : (r : Rat) * p = 1 - δ / 2 := by dsimp only [p]; grind only
            grind only
          · simp [hlt1]
        have hT1 : S_seq (s + 1) ≤ 1 := by
          dsimp only [S_seq]
          by_cases hlt1 : s + 1 < r
          · simp only [hlt1, ↓reduceIte]
            have hm := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le (s + 1) : (0 : Rat) ≤ ((s + 1 : Nat) : Rat)) (by grind only : 0 ≤ p)
            grind only
          · simp only [hlt1, ↓reduceIte]; grind only
        have hTx_le : S_seq (s + 1) + x ≤ S_seq s - lam := by
          dsimp only [S_seq]; simp only [hs_lt, ↓reduceIte]
          apply rat_le_of_mul_le_mul_right hr_pos
          by_cases hlt1 : s + 1 < r
          · simp only [hlt1, ↓reduceIte]
            have hc : ((s + 1 : Nat) : Rat) = (s : Rat) + 1 := by exact_mod_cast rfl
            rw [hc, hlam_eq]; dsimp only [p, x]
            have hid : (1 - ((s : Rat) + 1) * ((1 - δ / 2) / (r : Rat)) + (δ / 2) / (r : Rat)) * (r : Rat) =
                (1 - (s : Rat) * ((1 - δ / 2) / (r : Rat)) - (1 - δ) / (r : Rat)) * (r : Rat) := by grind only
            rw [hid]; exact Rat.le_refl
          · simp only [hlt1, ↓reduceIte, Rat.zero_add]
            have heq_r : s + 1 = r := by omega
            have hc : (s : Rat) + 1 = (r : Rat) := by exact_mod_cast heq_r
            have hs_eq : (s : Rat) = (r : Rat) - 1 := by grind only
            rw [hs_eq, hlam_eq]; dsimp only [p, x]
            have hid1 : ((δ / 2) / (r : Rat)) * (r : Rat) = δ / 2 := by grind only
            have hid2 : (1 - ((r : Rat) - 1) * ((1 - δ / 2) / (r : Rat)) - (1 - δ) / (r : Rat)) * (r : Rat) =
                δ / 2 + (r : Rat) * (δ / 2) := by grind only
            have hm_rδ : 0 ≤ (r : Rat) * (δ / 2) := Rat.mul_nonneg (by grind only) (by grind only)
            rw [hid1, hid2]; grind only
        have hmu_ge_x : x ≤ mu - (s : Rat) * lam := by
          have hs_le : (s : Rat) ≤ (r : Rat) - 1 := by
            have h1 : ((s + 1 : Nat) : Rat) ≤ (r : Rat) := by exact_mod_cast hsr
            have hc : ((s + 1 : Nat) : Rat) = (s : Rat) + 1 := by exact_mod_cast rfl
            grind only
          have hm := rat_mul_le_mul_right hs_le (by grind only : 0 ≤ lam)
          have hr1 : x ≤ mu - ((r : Rat) - 1) * lam := by
            apply rat_le_of_mul_le_mul_right hr_pos
            dsimp only [x, mu]; rw [hlam_eq]
            have hid1 : ((δ / 2) / (r : Rat)) * (r : Rat) = δ / 2 := by grind only
            have hid2 : (((r : Rat) - 1) / (r : Rat) - ((r : Rat) - 1) * ((1 - δ) / (r : Rat))) * (r : Rat) =
                ((r : Rat) - 1) * δ := by grind only
            have hm2 := rat_mul_le_mul_right (by grind only : (1 : Rat) / 2 ≤ (r : Rat) - 1) (by grind only : 0 ≤ δ)
            have hid3 : ((1 : Rat) / 2) * δ = δ / 2 := by grind only
            rw [hid3] at hm2
            rw [hid1, hid2]; exact hm2
          grind only
        have hbase_step := pow_one_add_le_shift_pow_mul hT0 hT1 hx_pos hWx2
        have hpow_W := rat_pow_le_pow (by grind only : 0 ≤ S_seq (s + 1) + x) hTx_le W
        have hm_tot := rat_mul_le_mul hpow_W hmu_ge_x
          (rat_pow_nonneg (by grind only) W) (by grind only)
        exact Rat.le_trans hbase_step hm_tot
      · -- `1 < B_seq (s + 1)`
        dsimp only [B_seq]
        have hp := rat_pow_lt_pow (by grind only) hq_gt1 (by omega : 1 ≤ s + 1)
        rw [rat_one_pow] at hp; exact hp
      · -- `B_seq s ^ W ≤ B_seq (s + 1) ^ (1 + W) * (lam ^ W * (lam ^ 1) ^ s)`
        dsimp only [B_seq]
        have hsub : s + 1 - 1 = s := by omega
        rw [hsub, Rat.pow_one, ← rat_pow_add lam W s,
            ← rat_pow_mul q s W, ← rat_pow_mul q (s + 1) (1 + W)]
        have hexp : (s + 1) * (1 + W) = s * W + 1 + (W + s) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        rw [hexp, rat_pow_add q (s * W + 1) (W + s), rat_pow_add q (s * W) 1, Rat.pow_one]
        have hcancel : (q ^ (s * W) * q * q ^ (W + s)) * lam ^ (W + s) =
            q ^ (s * W) * q * (q * lam) ^ (W + s) := by
          rw [rat_mul_pow q lam (W + s)]; grind only
        rw [hcancel, hqlam, rat_one_pow, Rat.mul_one]
        have hm := rat_mul_le_mul_left (by grind only : (1 : Rat) ≤ q)
          (rat_pow_nonneg (by grind only : 0 ≤ q) (s * W))
        grind only
  let B_r := B_seq r
  have hSr : S_seq r = 0 := by dsimp only [S_seq]; simp
  have hIter : Theorem63IteratedBase r r 0 B_r := by
    have h := hchain r (Nat.le_refl r)
    rw [hSr] at h; exact h
  have hq_le : q ≤ (1 + ε) * (r : Rat) := by
    dsimp only [q]
    rw [rat_div_le_iff h1mδ_pos]
    have h1pe_pos : 0 < 1 + ε := by grind only
    have hm_eps : δ * (1 + ε) ≤ ε := (rat_le_div_iff h1pe_pos).mp hδ_le_eps
    have h1 : 1 ≤ (1 + ε) * (1 - δ) := by grind only
    have hm_r := rat_mul_le_mul_right h1 (by grind only : 0 ≤ (r : Rat))
    grind only
  have hBr_le : B_r ≤ ((1 + ε) * (r : Rat)) ^ r :=
    rat_pow_le_pow (by grind only) hq_le r
  have hr_le_q : (r : Rat) ≤ q := by
    dsimp only [q]; rw [rat_le_div_iff h1mδ_pos]
    have hm := rat_mul_le_mul_left (by grind only : 1 - δ ≤ 1) (by grind only : 0 ≤ (r : Rat))
    grind only
  have hrr_le_Br : (r : Rat) ^ r ≤ B_r :=
    rat_pow_le_pow (by grind only) hr_le_q r
  have hAdm : LevelAdmissible r r 0 B_r :=
    levelAdmissible_mono (erdos_szekeres_level_r_r_pow_r hr) (by grind only) Rat.le_refl hrr_le_Br
  exact ⟨B_r, hBr_le, hIter, hAdm⟩

/-- **Explicit $r = 5$ Corollary (`theorem_6_3_r5_approaches_3125`, Kim–Liu Section 8, line 986):**
    For `r = 5` (`5^5 = 3125`) and **every** rational `ε > 0`, iterating Theorem 6.3 five times
    from `(1, 1)` with vanishing rational weights achieves `B_5 ≤ 3125 * (1 + ε)^5`. -/
theorem theorem_6_3_r5_approaches_3125 {ε : Rat} (hε : 0 < ε) :
    ∃ B_5 : Rat,
      B_5 ≤ (3125 : Rat) * (1 + ε) ^ 5 ∧
      Theorem63IteratedBase 5 5 0 B_5 ∧
      LevelAdmissible 5 5 0 B_5 := by
  obtain ⟨B_5, hle, hIter, hAdm⟩ := theorem_6_3_iterated_infimum_le_r_pow_r (r := 5) (by decide) hε
  have h3125 : ((1 + ε) * ((5 : Nat) : Rat)) ^ 5 = (3125 : Rat) * (1 + ε) ^ 5 := by
    rw [rat_mul_pow]
    have hc5 : (((5 : Nat) : Rat)) ^ 5 = 3125 := by
      have h1 : (((5 : Nat) : Rat)) = 5 := by exact_mod_cast rfl
      rw [h1]
      simp only [Rat.pow_succ, Rat.pow_zero]; grind only
    rw [hc5]; grind only
  rw [h3125] at hle
  exact ⟨B_5, hle, hIter, hAdm⟩

/-! ## Section 3: Lu–Wang-Type Universal Self-Consistent Lower Barriers (Kim–Liu line 984) -/

/-! ### Part 3A: Iterated 0-Stage Weighted-Book Trees & the Sharp Hyperbola $(2 - \sigma)(2 - \tau) \ge 2$ -/

/-- Inductive derivation tree of admissible pairs `(σ, τ)` generated by Erdős–Szekeres, symmetry,
    monotonicity, log-free rational cone interpolation, and Weighted-Book Corollary 4.3 + Lemma 4.6
    (`IsBelowKappa`) where the off-diagonal page bound `(σ_p, τ_p)` may come from **any** earlier
    derived node in the tree. -/
inductive WeightedBookDeriv : Rat → Rat → Prop where
  | erdos_szekeres {σ τ : Rat}
      (hσ0 : 0 < σ) (hτ0 : 0 < τ) (hsum : σ + τ ≤ 1) :
      WeightedBookDeriv σ τ
  | symm {σ τ : Rat}
      (h : WeightedBookDeriv σ τ) :
      WeightedBookDeriv τ σ
  | mono {σ τ σ' τ' : Rat}
      (h : WeightedBookDeriv σ τ)
      (hσ' : 0 < σ') (hτ' : 0 < τ')
      (hle1 : σ' ≤ σ) (hle2 : τ' ≤ τ) :
      WeightedBookDeriv σ' τ'
  | cone {σ1 τ1 σ2 τ2 σ τ : Rat} {a b : Nat}
      (h1 : WeightedBookDeriv σ1 τ1)
      (h2 : WeightedBookDeriv σ2 τ2)
      (hab : 1 ≤ a + b)
      (hσ0 : 0 < σ) (hτ0 : 0 < τ)
      (hσ : σ ^ (a + b) ≤ σ1 ^ a * σ2 ^ b)
      (hτ : τ ^ (a + b) ≤ τ1 ^ a * τ2 ^ b) :
      WeightedBookDeriv σ τ
  | book_lemma_4_6 {σ_p τ_p p mu lam nu σ τ : Rat} {wn wd : Nat}
      (hpage : WeightedBookDeriv σ_p τ_p)
      (hkap : IsBelowKappa p mu wn wd lam)
      (hlam_p : lam ≤ σ_p) (hnu0 : 0 < nu) (hnu_p : nu ≤ τ_p)
      (hσ0 : 0 < σ) (hσ1 : σ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
      (hp_tau : p ≤ 1 - τ)
      (hred : σ ^ (wn + wd) ≤ lam ^ wd)
      (hblue : τ ^ (wn + wd) ≤ nu ^ wd * mu ^ wn) :
      WeightedBookDeriv σ τ

/-- Two-application `am_gm_two_blocks` concavity of `log(2 - e^x)`:
    if `σ ^ (a + b) ≤ σ1 ^ a * σ2 ^ b` with `0 ≤ σ1, σ2 ≤ 2`, then
    `(2 - σ1) ^ a * (2 - σ2) ^ b ≤ (2 - σ) ^ (a + b)`. -/
private theorem two_sub_geom_pow_ge {a b : Nat} (hab : 1 ≤ a + b)
    {σ1 σ2 σ : Rat} (hσ0 : 0 ≤ σ)
    (h1_0 : 0 ≤ σ1) (h1_2 : σ1 ≤ 2) (h2_0 : 0 ≤ σ2) (h2_2 : σ2 ≤ 2)
    (hgeom : σ ^ (a + b) ≤ σ1 ^ a * σ2 ^ b) :
    (2 - σ1) ^ a * (2 - σ2) ^ b ≤ (2 - σ) ^ (a + b) := by
  have hab_pos : (0 : Rat) < ((a + b : Nat) : Rat) := by exact_mod_cast (by omega : 0 < a + b)
  have hab_ne : ((a + b : Nat) : Rat) ≠ 0 := by grind only
  have hab_cast : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by exact_mod_cast rfl
  let m := ((a : Rat) * σ1 + (b : Rat) * σ2) / ((a + b : Nat) : Rat)
  have hm_nn : 0 ≤ m := rat_div_nonneg
    (by
      have ha_nn : (0 : Rat) ≤ (a : Rat) := by exact_mod_cast Nat.zero_le a
      have hb_nn : (0 : Rat) ≤ (b : Rat) := by exact_mod_cast Nat.zero_le b
      have := Rat.mul_nonneg ha_nn h1_0
      have := Rat.mul_nonneg hb_nn h2_0
      grind only)
    hab_pos
  have ham1 := am_gm_two_blocks hab h1_0 h2_0
  have hσ_le_m : σ ≤ m :=
    rat_le_of_pow_le_pow hσ0 hm_nn hab (Rat.le_trans hgeom ham1)
  have ham2 := am_gm_two_blocks hab (x := 2 - σ1) (y := 2 - σ2) (by grind only) (by grind only)
  have hmean2 : ((a : Rat) * (2 - σ1) + (b : Rat) * (2 - σ2)) / ((a + b : Nat) : Rat) = 2 - m := by
    dsimp only [m]; rw [hab_cast] at hab_ne ⊢; grind only
  rw [hmean2] at ham2
  have hm_le2 : m ≤ 2 := by
    dsimp only [m]; rw [rat_div_le_iff hab_pos, hab_cast]
    have ha_nn : (0 : Rat) ≤ (a : Rat) := by exact_mod_cast Nat.zero_le a
    have hb_nn : (0 : Rat) ≤ (b : Rat) := by exact_mod_cast Nat.zero_le b
    have := rat_mul_le_mul_left h1_2 ha_nn
    have := rat_mul_le_mul_left h2_2 hb_nn
    grind only
  exact Rat.le_trans ham2 (rat_pow_le_pow (by grind only) (by grind only : 2 - m ≤ 2 - σ) (a + b))

private theorem qB1_pos {a u : Rat} (ha : 1 ≤ a) (hu0 : 0 < u) (hu1 : u < 1)
    (hgap : (a + 1) * u ≤ a) :
    0 < (a + 1) * (1 + u) * (1 + u) * (a - 1 - a * u) + 2 + 2 * (a + 1) * u := by
  have hid : (a + 1) * (1 + u) * (1 + u) * (a - 1 - a * u) + 2 + 2 * (a + 1) * u =
      (1 - u * u) + 2 * (a * u) + a * ((1 + u) * (1 + u)) * (a - (a + 1) * u) := by
    grind only
  rw [hid]
  have h1 : 0 < 1 - u * u := by
    have : u * u < 1 * 1 := by
      have hm1 := rat_mul_lt_mul_left hu1 hu0
      grind only
    grind only
  have h2 : 0 < 2 * (a * u) := by
    have := Rat.mul_pos (by grind only : 0 < a) hu0
    grind only
  have h3 : 0 ≤ a * ((1 + u) * (1 + u)) * (a - (a + 1) * u) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind only) (Rat.mul_nonneg (by grind only) (by grind only)))
      (by grind only)
  grind only

private theorem qB2_pos {a u : Rat} (ha : 1 ≤ a) (hu0 : 0 < u) (hu1 : u < 1)
    (hgap : a ≤ (a + 1) * u) :
    0 < (1 + u) * (1 + u) * (a - 1 - a * u) + 2 * (1 + u - a + a * u) := by
  have hid : (1 + u) * (1 + u) * (a - 1 - a * u) + 2 * (1 + u - a + a * u) =
      (1 - u) * ((1 + u) + a * (2 * u + u * u - 1)) := by
    grind only
  rw [hid]
  have hu_half : (1 : Rat) / 2 ≤ u := by
    have h2u : a * (1 - u) ≤ u := by grind only
    have h1 : 1 * (1 - u) ≤ a * (1 - u) := rat_mul_le_mul_right ha (by grind only)
    grind only
  have h2u_pos : 0 < 2 * u + u * u - 1 := by
    have hsq : 0 < u * u := Rat.mul_pos hu0 hu0
    grind only
  have ha_term : 0 < a * (2 * u + u * u - 1) := Rat.mul_pos (by grind only) h2u_pos
  exact Rat.mul_pos (by grind only) (by grind only)

private theorem qA2_pos {a u : Rat} (ha0 : 0 < a) (ha1 : a ≤ 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hgap : a ≤ (a + 1) * u) :
    0 < (1 + u) * (2 * u + a * (1 - u)) * (a - 1 - u) + 4 * u * (1 + (1 - a) * u) := by
  have hid : (1 + u) * (2 * u + a * (1 - u)) * (a - 1 - u) + 4 * u * (1 + (1 - a) * u) =
      (1 - u) * (((a + 1) * u - a) + u * (1 - a + a * a) + (2 - a) * (u * u) + a * a) := by
    grind only
  rw [hid]
  have ht1 : 0 ≤ (a + 1) * u - a := by grind only
  have ht2 : 0 < u * (1 - a + a * a) :=
    Rat.mul_pos hu0 (by have := Rat.mul_pos ha0 ha0; grind only)
  have ht3 : 0 < (2 - a) * (u * u) :=
    Rat.mul_pos (by grind only) (Rat.mul_pos hu0 hu0)
  have ht4 : 0 < a * a := Rat.mul_pos ha0 ha0
  exact Rat.mul_pos (by grind only) (by grind only)

private theorem qA1_pos {a u : Rat} (_ha0 : 0 < a) (ha1 : a ≤ 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hgap : (a + 1) * u ≤ a) :
    0 < (1 + u) * (2 * a + (a + 1) * u) * (a - 1 - u) + 2 * (1 + (1 - a) * u) * (a + (a + 1) * u) := by
  let q := (1 + u) * (2 * a + (a + 1) * u) * (a - 1 - u) + 2 * (1 + (1 - a) * u) * (a + (a + 1) * u)
  change 0 < q
  have h1mu_pos : 0 < (1 - u) * (1 - u) := Rat.mul_pos (by grind only) (by grind only)
  apply rat_lt_of_mul_lt_mul_left (by grind only : 0 ≤ (1 - u) * (1 - u))
  rw [Rat.mul_zero]
  have hid : ((1 - u) * (1 - u)) * q =
      (2 + u - u * u) * ((a * (1 - u) - u) * (a * (1 - u) - u)) +
      (u * (4 - u) + (u * u) * (u * u)) * (a * (1 - u) - u) +
      u * ((1 - 2 * (u * u)) + 3 * (u * (u * u))) := by
    dsimp only [q]; grind only
  rw [hid]
  have hu_half : u ≤ (1 : Rat) / 2 := by
    have h1 : a * (1 - u) ≤ 1 * (1 - u) := rat_mul_le_mul_right ha1 (by grind only)
    grind only
  have hu2_le : u * u ≤ (1 : Rat) / 4 := by
    have hm := rat_mul_le_mul hu_half hu_half (by grind only) (by grind only)
    grind only
  have hdiff_nn : 0 ≤ a * (1 - u) - u := by grind only
  have ht1 : 0 ≤ (2 + u - u * u) * ((a * (1 - u) - u) * (a * (1 - u) - u)) :=
    Rat.mul_nonneg (by grind only) (Rat.mul_nonneg hdiff_nn hdiff_nn)
  have hu4_nn : 0 ≤ (u * u) * (u * u) := Rat.mul_nonneg (Rat.mul_nonneg (by grind only) (by grind only))
    (Rat.mul_nonneg (by grind only) (by grind only))
  have ht2 : 0 ≤ (u * (4 - u) + (u * u) * (u * u)) * (a * (1 - u) - u) :=
    Rat.mul_nonneg
      (by have := Rat.mul_pos hu0 (by grind only : 0 < 4 - u); grind only)
      hdiff_nn
  have hu3_pos : 0 < u * (u * u) := Rat.mul_pos hu0 (Rat.mul_pos hu0 hu0)
  have ht3 : 0 < u * ((1 - 2 * (u * u)) + 3 * (u * (u * u))) :=
    Rat.mul_pos hu0 (by grind only)
  grind only

private theorem wb_id_B1_div {a u : Rat} (ha0 : 0 < a) (hu0 : 0 < u) :
    ((2 * u) / (1 + u)) / ((2 * (a + 1) * u) / (a + (a + 1) * u)) =
      1 + -(1 / ((a + 1) * (1 + u))) := by
  have h1 : 1 + u ≠ 0 := by grind only
  have h2 : a + (a + 1) * u ≠ 0 := by
    have := Rat.mul_pos (by grind only : 0 < a + 1) hu0; grind only
  have h3 : 2 * (a + 1) * u ≠ 0 := by
    have := Rat.mul_pos (by grind only : 0 < 2 * (a + 1)) hu0; grind only
  have h4 : (a + 1) * (1 + u) ≠ 0 := by
    have := Rat.mul_pos (by grind only : 0 < a + 1) (by grind only : 0 < 1 + u); grind only
  have hneg : 1 + -(1 / ((a + 1) * (1 + u))) = 1 - 1 / ((a + 1) * (1 + u)) := by grind only
  rw [hneg, sb_div_div_eq h1 h3 h2, sb_sub_div h4,
      sb_div_eq_div_iff (by grind only) h4]
  grind only

private theorem wb_id_B1_diff {a u : Rat} (ha0 : 0 < a) (_hu0 : 0 < u) :
    (a + 1) * ((1 + u) * (1 + u)) *
      ((1 - u) * (1 + a * u) + ((2 * u) / (1 + u)) * (1 - a / ((a + 1) * (1 + u))) - 1) =
    u * ((a + 1) * (1 + u) * (1 + u) * (a - 1 - a * u) + 2 + 2 * (a + 1) * u) := by
  have h1 : 1 + u ≠ 0 := by grind only
  have h4 : (a + 1) * (1 + u) ≠ 0 := by
    have := Rat.mul_pos (by grind only : 0 < a + 1) (by grind only : 0 < 1 + u); grind only
  rw [sb_sub_div h4, sb_div_mul_div h1 h4, sb_add_div (by grind only),
      sb_div_sub (by grind only), sb_mul_div_assoc (by grind only),
      sb_div_eq_iff (by grind only)]
  grind only

private theorem wb_id_B2_diff {a u : Rat} (hu0 : 0 < u) :
    ((1 + u) * (1 + u)) *
      ((1 - u) * (1 + a * u) + ((2 * u) / (1 + u)) * (1 + a * (((2 * u) / (1 + u)) - 1)) - 1) =
    u * ((1 + u) * (1 + u) * (a - 1 - a * u) + 2 * (1 + u - a + a * u)) := by
  have h1 : 1 + u ≠ 0 := by grind only
  have hsub1 : (2 * u) / (1 + u) - 1 = (u - 1) / (1 + u) := by
    rw [sb_div_sub h1, sb_div_eq_div_iff h1 h1]; grind only
  rw [hsub1, sb_mul_div_assoc h1, sb_add_div h1, sb_div_mul_div h1 h1,
      sb_add_div (by grind only), sb_div_sub (by grind only),
      sb_mul_div_assoc (by grind only), sb_div_eq_iff (by grind only)]
  grind only

private theorem wb_id_A1_div {a u : Rat} (ha0 : 0 < a) (hu0 : 0 < u) :
    ((2 * (a + 1) * u) / (a + (a + 1) * u)) / ((2 * u) / (1 + u)) =
      1 + 1 / (a + (a + 1) * u) := by
  have h1 : 1 + u ≠ 0 := by grind only
  have h2 : a + (a + 1) * u ≠ 0 := by
    have := Rat.mul_pos (by grind only : 0 < a + 1) hu0; grind only
  have h2u : 2 * u ≠ 0 := by grind only
  rw [sb_div_div_eq h2 h2u h1, sb_add_div h2,
      sb_div_eq_div_iff (by grind only) h2]
  grind only

private theorem wb_id_A1_s2 {a u : Rat} (ha0 : 0 < a) (hu0 : 0 < u) :
    1 + a * (1 / (a + (a + 1) * u)) =
      1 / ((a + (a + 1) * u) / (2 * a + (a + 1) * u)) := by
  have hnum : 0 < a + (a + 1) * u := by
    have := Rat.mul_pos (by grind only : 0 < a + 1) hu0; grind only
  have hden : 0 < 2 * a + (a + 1) * u := by grind only
  have h2 : a + (a + 1) * u ≠ 0 := by grind only
  have h3 : 2 * a + (a + 1) * u ≠ 0 := by grind only
  have hs2 : (a + (a + 1) * u) / (2 * a + (a + 1) * u) ≠ 0 := by
    have := rat_div_pos hnum hden; grind only
  rw [sb_mul_div_assoc h2, sb_add_div h2, sb_eq_div_iff hs2,
      sb_div_mul_div h2 h3, sb_div_eq_iff (by grind only)]
  grind only

private theorem wb_id_A1_diff {a u : Rat} (ha0 : 0 < a) (ha1 : a ≤ 1) (hu0 : 0 < u) :
    ((1 + u) * (1 + (1 - a) * u) * (2 * a + (a + 1) * u)) *
      ((1 - u) * ((1 + u) / (1 + (1 - a) * u)) +
        ((2 * u) / (1 + u)) * ((a + (a + 1) * u) / (2 * a + (a + 1) * u)) - 1) =
    u * ((1 + u) * (2 * a + (a + 1) * u) * (a - 1 - u) +
      2 * (1 + (1 - a) * u) * (a + (a + 1) * u)) := by
  have h1 : 1 + u ≠ 0 := by grind only
  have hdenA : 1 + (1 - a) * u ≠ 0 := by
    have := Rat.mul_nonneg (by grind only : 0 ≤ 1 - a) (by grind only : 0 ≤ u); grind only
  have hden2 : 2 * a + (a + 1) * u ≠ 0 := by
    have := Rat.mul_pos (by grind only : 0 < a + 1) hu0; grind only
  rw [sb_mul_div_assoc hdenA, sb_div_mul_div h1 hden2,
      sb_div_add_div hdenA (by grind only), sb_div_sub (by grind only),
      sb_mul_div_assoc (by grind only), sb_div_eq_iff (by grind only)]
  grind only

private theorem wb_id_A2_inv {u : Rat} (hu0 : 0 < u) :
    1 / ((2 * u) / (1 + u)) = 1 + (1 - u) / (2 * u) := by
  have h1 : 1 + u ≠ 0 := by grind only
  have h2u : 2 * u ≠ 0 := by grind only
  have hτ : (2 * u) / (1 + u) ≠ 0 := by
    have := rat_div_pos (by grind only : 0 < 2 * u) (by grind only : 0 < 1 + u); grind only
  rw [sb_add_div h2u, sb_div_eq_iff hτ, sb_div_mul_div h2u h1,
      sb_eq_div_iff (by grind only)]
  grind only

private theorem wb_id_A2_s2 {a u : Rat} (ha0 : 0 < a) (hu0 : 0 < u) (hu1 : u < 1) :
    1 + a * ((1 - u) / (2 * u)) =
      1 / ((2 * u) / (2 * u + a * (1 - u))) := by
  have h2u : 2 * u ≠ 0 := by grind only
  have hden : 0 < 2 * u + a * (1 - u) := by
    have := Rat.mul_pos ha0 (by grind only : 0 < 1 - u); grind only
  have hden_ne : 2 * u + a * (1 - u) ≠ 0 := by grind only
  have hs2 : (2 * u) / (2 * u + a * (1 - u)) ≠ 0 := by
    have := rat_div_pos (by grind only : 0 < 2 * u) hden; grind only
  rw [sb_mul_div_assoc h2u, sb_add_div h2u, sb_eq_div_iff hs2,
      sb_div_mul_div h2u hden_ne, sb_div_eq_iff (by grind only)]
  grind only

private theorem wb_id_A2_diff {a u : Rat} (ha0 : 0 < a) (ha1 : a ≤ 1) (hu0 : 0 < u) (hu1 : u < 1) :
    ((1 + u) * (1 + (1 - a) * u) * (2 * u + a * (1 - u))) *
      ((1 - u) * ((1 + u) / (1 + (1 - a) * u)) +
        ((2 * u) / (1 + u)) * ((2 * u) / (2 * u + a * (1 - u))) - 1) =
    u * ((1 + u) * (2 * u + a * (1 - u)) * (a - 1 - u) +
      4 * u * (1 + (1 - a) * u)) := by
  have h1 : 1 + u ≠ 0 := by grind only
  have hdenA : 1 + (1 - a) * u ≠ 0 := by
    have := Rat.mul_nonneg (by grind only : 0 ≤ 1 - a) (by grind only : 0 ≤ u); grind only
  have hden2 : 2 * u + a * (1 - u) ≠ 0 := by
    have := Rat.mul_pos ha0 (by grind only : 0 < 1 - u); grind only
  rw [sb_mul_div_assoc hdenA, sb_div_mul_div h1 hden2,
      sb_div_add_div hdenA (by grind only), sb_div_sub (by grind only),
      sb_mul_div_assoc (by grind only), sb_div_eq_iff (by grind only)]
  grind only

private theorem wb_id_ratio_eq {wn wd : Rat} (hwn : wn ≠ 0) (hwd : wd ≠ 0) (u : Rat) :
    ((wn + wd) / wd) * (-u) = -(((wd / wn + 1) * u) / (wd / wn)) := by
  have ha : wd / wn ≠ 0 := by
    intro h0
    have hm := congrArg (fun t => t * wn) h0
    rw [rat_div_mul_cancel hwn, Rat.zero_mul] at hm
    exact hwd hm
  apply sb_eq_of_mul_right ha
  apply sb_eq_of_mul_right hwn
  have hl : ((wn + wd) / wd) * (-u) * (wd / wn) * wn =
      (((wn + wd) / wd) * ((wd / wn) * wn)) * (-u) := by grind only
  rw [hl, rat_div_mul_cancel hwn, rat_div_mul_cancel hwd]
  have hr : -(((wd / wn + 1) * u) / (wd / wn)) * (wd / wn) * wn =
      -((((wd / wn + 1) * u) / (wd / wn) * (wd / wn)) * wn) := by grind only
  rw [hr, rat_div_mul_cancel ha]
  have hr2 : -(((wd / wn + 1) * u) * wn) = -(((wd / wn) * wn + wn) * u) := by grind only
  rw [hr2, rat_div_mul_cancel hwn]
  grind only

/-- Structural invariance theorem for `WeightedBookDeriv`:
    every node `(σ, τ)` satisfies `0 < σ < 1`, `0 < τ < 1`, and `(2 - σ) * (2 - τ) ≥ 2`. -/
theorem weightedBookDeriv_hyperbola {σ τ : Rat} (h : WeightedBookDeriv σ τ) :
    0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧ 2 ≤ (2 - σ) * (2 - τ) := by
  induction h with
  | @erdos_szekeres σ τ hσ0 hτ0 hsum =>
    refine ⟨hσ0, by grind only, hτ0, by grind only, ?_⟩
    have hprod : 0 < σ * τ := Rat.mul_pos hσ0 hτ0
    grind only
  | @symm σ τ _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    exact ⟨h3, h4, h1, h2, by grind only⟩
  | @mono σ τ σ' τ' _ hσ' hτ' hle1 hle2 ih =>
    obtain ⟨_, hσ1, _, hτ1, hhyp⟩ := ih
    have hm := rat_mul_le_mul (by grind only : 2 - σ ≤ 2 - σ') (by grind only : 2 - τ ≤ 2 - τ')
      (by grind only) (by grind only)
    exact ⟨hσ', sb_lt_of_le_of_lt hle1 hσ1, hτ', sb_lt_of_le_of_lt hle2 hτ1, Rat.le_trans hhyp hm⟩
  | @cone σ1 τ1 σ2 τ2 σ τ a b _ _ hab hσ0 hτ0 hσ hτ ih1 ih2 =>
    obtain ⟨_, hσ1_1, _, hτ1_1, hhyp1⟩ := ih1
    obtain ⟨_, hσ2_1, _, hτ2_1, hhyp2⟩ := ih2
    have hσ_lt1 : σ < 1 := by
      have hp1 : σ1 ^ a < 1 ∨ a = 0 := by
        cases a with
        | zero => exact Or.inr rfl
        | succ a' =>
          left
          have hp := rat_pow_lt_pow (by grind only) hσ1_1 (by omega : 1 ≤ a' + 1)
          rw [rat_one_pow] at hp; exact hp
      have hp2 : σ2 ^ b < 1 ∨ b = 0 := by
        cases b with
        | zero => exact Or.inr rfl
        | succ b' =>
          left
          have hp := rat_pow_lt_pow (by grind only) hσ2_1 (by omega : 1 ≤ b' + 1)
          rw [rat_one_pow] at hp; exact hp
      have hprod_lt1 : σ1 ^ a * σ2 ^ b < 1 := by
        have hle1 : σ1 ^ a ≤ 1 := rat_pow_le_one (by grind only) (by grind only) a
        have hle2 : σ2 ^ b ≤ 1 := rat_pow_le_one (by grind only) (by grind only) b
        rcases hp1 with ha_lt | ha0
        · have hm := rat_mul_le_mul (Rat.le_refl (a := σ1 ^ a)) hle2
            (rat_pow_nonneg (by grind only) a) (by grind only)
          grind only
        · subst ha0
          rcases hp2 with hb_lt | hb0
          · rw [Rat.pow_zero, Rat.one_mul]; exact hb_lt
          · omega
      have hpow_lt : σ ^ (a + b) < 1 ^ (a + b) := by
        rw [rat_one_pow]; exact sb_lt_of_le_of_lt hσ hprod_lt1
      exact rat_lt_of_pow_lt_pow (by grind only) (by grind only) hpow_lt
    have hτ_lt1 : τ < 1 := by
      have hle1 : τ1 ^ a ≤ 1 := rat_pow_le_one (by grind only) (by grind only) a
      have hle2 : τ2 ^ b ≤ 1 := rat_pow_le_one (by grind only) (by grind only) b
      have hprod_lt1 : τ1 ^ a * τ2 ^ b < 1 := by
        cases a with
        | zero =>
          rw [Rat.pow_zero, Rat.one_mul]
          have hp := rat_pow_lt_pow (by grind only) hτ2_1 (by omega : 1 ≤ b)
          rw [rat_one_pow] at hp; exact hp
        | succ a' =>
          have hp := rat_pow_lt_pow (by grind only) hτ1_1 (by omega : 1 ≤ a' + 1)
          rw [rat_one_pow] at hp
          have hm := rat_mul_le_mul (Rat.le_refl (a := τ1 ^ (a' + 1))) hle2
            (rat_pow_nonneg (by grind only) _) (by grind only)
          grind only
      have hpow_lt : τ ^ (a + b) < 1 ^ (a + b) := by
        rw [rat_one_pow]; exact sb_lt_of_le_of_lt hτ hprod_lt1
      exact rat_lt_of_pow_lt_pow (by grind only) (by grind only) hpow_lt
    have hgσ := two_sub_geom_pow_ge hab (by grind only) (by grind only) (by grind only)
      (by grind only) (by grind only) hσ
    have hgτ := two_sub_geom_pow_ge hab (by grind only) (by grind only) (by grind only)
      (by grind only) (by grind only) hτ
    have hp_hyp1 := rat_pow_le_pow (by grind only) hhyp1 a
    have hp_hyp2 := rat_pow_le_pow (by grind only) hhyp2 b
    have hm_hyp := rat_mul_le_mul hp_hyp1 hp_hyp2
      (rat_pow_nonneg (by grind only) a)
      (rat_pow_nonneg (Rat.mul_nonneg (by grind only) (by grind only)) b)
    rw [← rat_pow_add 2 a b, rat_mul_pow (2 - σ1) (2 - τ1) a, rat_mul_pow (2 - σ2) (2 - τ2) b] at hm_hyp
    have hrearr : ((2 - σ1) ^ a * (2 - τ1) ^ a) * ((2 - σ2) ^ b * (2 - τ2) ^ b) =
        ((2 - σ1) ^ a * (2 - σ2) ^ b) * ((2 - τ1) ^ a * (2 - τ2) ^ b) := by grind only
    rw [hrearr] at hm_hyp
    have hm_top := rat_mul_le_mul hgσ hgτ
      (Rat.mul_nonneg (rat_pow_nonneg (by grind only) a) (rat_pow_nonneg (by grind only) b))
      (rat_pow_nonneg (by grind only) (a + b))
    rw [← rat_mul_pow (2 - σ) (2 - τ) (a + b)] at hm_top
    have htot := Rat.le_trans hm_hyp hm_top
    exact ⟨hσ0, hσ_lt1, hτ0, hτ_lt1,
      rat_le_of_pow_le_pow (by grind only) (Rat.mul_nonneg (by grind only) (by grind only)) hab htot⟩
  | @book_lemma_4_6 σ_p τ_p p mu lam nu σ τ wn wd hpage hkap hlam_p hnu0 hnu_p hσ0 hσ1 hτ0 hτ1 hp_tau hred hblue ih_p =>
    obtain ⟨_, hσp1, _, hτp1, hhyp_p⟩ := ih_p
    refine ⟨hσ0, hσ1, hτ0, hτ1, ?_⟩
    obtain ⟨hp0, _, hmu0, hmu1, hlam0, hwn1, hwd1⟩ := isBelowKappa_params hkap
    have hkap0 := isBelowKappa_lt_zero_eta hkap
    clear hkap hpage
    have hlam1 : lam < 1 := sb_lt_of_le_of_lt hlam_p hσp1
    have hnu1 : nu < 1 := by
      have hm_p := rat_mul_le_mul (by grind only : 2 - σ_p ≤ 2 - lam) (by grind only : 2 - τ_p ≤ 2 - nu)
        (by grind only) (by grind only)
      have hhyp_ln : 2 ≤ (2 - lam) * (2 - nu) := Rat.le_trans hhyp_p hm_p
      exact Classical.byContradiction fun hge1 => by
        have h2mnu : 2 - nu ≤ 1 := by grind only
        have hm2 := rat_mul_le_mul_left h2mnu (by grind only : 0 ≤ 2 - lam)
        grind only
    have hnu_hyp : nu ≤ (2 * (1 - lam)) / (2 - lam) := by
      have hm_p := rat_mul_le_mul (by grind only : 2 - σ_p ≤ 2 - lam) (by grind only : 2 - τ_p ≤ 2 - nu)
        (by grind only) (by grind only)
      have hhyp_ln : 2 ≤ (2 - lam) * (2 - nu) := Rat.le_trans hhyp_p hm_p
      rw [rat_le_div_iff (by grind only : 0 < 2 - lam)]
      grind only
    exact Classical.byContradiction fun hnot => by
      have hlt2 : (2 - σ) * (2 - τ) < 2 := by grind only
      let u := τ / (2 - τ)
      have h2mτ_pos : 0 < 2 - τ := by grind only
      have h2mτ_ne : 2 - τ ≠ 0 := by grind only
      have hu0 : 0 < u := rat_div_pos hτ0 h2mτ_pos
      have hu1 : u < 1 := (rat_div_lt_iff h2mτ_pos).mpr (by grind only)
      let r := 1 - u
      have hr0 : 0 < r := by dsimp only [r]; grind only
      have h1pu_pos : 0 < 1 + u := by grind only
      have h1pu_ne : 1 + u ≠ 0 := by grind only
      have hτ_eq : τ = (2 * u) / (1 + u) := by
        dsimp only [u]
        rw [sb_add_div h2mτ_ne, sb_mul_div_assoc h2mτ_ne,
            sb_div_div_eq h2mτ_ne (by grind only : 1 * (2 - τ) + τ ≠ 0) h2mτ_ne,
            sb_eq_div_iff (by grind only)]
        grind only
      have h1mτ_eq : 1 - τ = r / (1 + u) := by
        dsimp only [r]; rw [hτ_eq, sb_sub_div h1pu_ne, sb_div_eq_div_iff h1pu_ne h1pu_ne]
        grind only
      have hr_lt_σ : r < σ := by
        dsimp only [r, u]
        rw [sb_sub_div h2mτ_ne, rat_div_lt_iff h2mτ_pos]
        grind only
      have hr_lt_lam : r ^ (wn + wd) < lam ^ wd :=
        sb_lt_of_lt_of_le (rat_pow_lt_pow (by grind only) hr_lt_σ (by omega)) hred
      -- Derive `star1 : r ^ wn * (1 + u) ^ wd < (1 - mu) ^ wn`:
      have hp_wd : p ^ wd ≤ (1 - τ) ^ wd := rat_pow_le_pow (by grind only) hp_tau wd
      have hlam_lt_1mτ : lam ^ wd < (1 - mu) ^ wn * (1 - τ) ^ wd :=
        sb_lt_of_lt_of_le hkap0 (rat_mul_le_mul_left hp_wd (rat_pow_nonneg (by grind only) wn))
      have hr_lt_rhs : r ^ (wn + wd) < (1 - mu) ^ wn * (1 - τ) ^ wd :=
        sb_lt_trans hr_lt_lam hlam_lt_1mτ
      rw [rat_pow_add r wn wd, h1mτ_eq, rat_div_pow r (1 + u) h1pu_ne wd] at hr_lt_rhs
      have h1pu_wd_pos : 0 < (1 + u) ^ wd := rat_pow_pos h1pu_pos wd
      have h1pu_wd_ne : (1 + u) ^ wd ≠ 0 := by grind only
      have hm_1pu := rat_mul_lt_mul_right hr_lt_rhs h1pu_wd_pos
      have hrhs_simp : ((1 - mu) ^ wn * (r ^ wd / (1 + u) ^ wd)) * (1 + u) ^ wd =
          ((1 - mu) ^ wn) * r ^ wd := by
        rw [sb_mul_div_assoc h1pu_wd_ne, rat_div_mul_cancel h1pu_wd_ne]
      have hlhs_simp : (r ^ wn * r ^ wd) * (1 + u) ^ wd = (r ^ wn * (1 + u) ^ wd) * r ^ wd := by grind only
      rw [hrhs_simp, hlhs_simp] at hm_1pu
      have hstar1 : r ^ wn * (1 + u) ^ wd < (1 - mu) ^ wn := by
        apply rat_lt_of_mul_lt_mul_left (by have := rat_pow_pos hr0 wd; grind only : 0 ≤ r ^ wd)
        grind only
      -- Set `a := (wd : Rat) / (wn : Rat) > 0`:
      have hwn_pos : (0 : Rat) < (wn : Rat) := by exact_mod_cast (by omega : 0 < wn)
      have hwd_pos : (0 : Rat) < (wd : Rat) := by exact_mod_cast (by omega : 0 < wd)
      have hwn_ne : (wn : Rat) ≠ 0 := by grind only
      have hwd_ne : (wd : Rat) ≠ 0 := by grind only
      let a := (wd : Rat) / (wn : Rat)
      have ha0 : 0 < a := rat_div_pos hwd_pos hwn_pos
      -- Common helper in Subcase 1 (`(a + 1) * u ≤ a`): `nu < (2 * (a + 1) * u) / (a + (a + 1) * u)`
      have hfl_bound : (a + 1) * u ≤ a →
          nu < (2 * (a + 1) * u) / (a + (a + 1) * u) := by
        intro hgap
        have hpt := power_tangent_convex (q := wd) (p := wn + wd) hwd1 (by omega) (s := -u) (by grind only)
        have hratio_eq : (((wn + wd : Nat) : Rat) / (wd : Rat)) * (-u) = -(((a + 1) * u) / a) := by
          have hc : ((wn + wd : Nat) : Rat) = (wn : Rat) + (wd : Rat) := by exact_mod_cast rfl
          rw [hc]; dsimp only [a]
          exact wb_id_ratio_eq hwn_ne hwd_ne u
        rw [hratio_eq] at hpt
        have harg_nn : 0 ≤ 1 + -(((a + 1) * u) / a) := by
          have hd : ((a + 1) * u) / a ≤ 1 := (rat_div_le_iff ha0).mpr (by rw [Rat.one_mul]; exact hgap)
          grind only
        have h1mu_r : 1 + -u = r := by dsimp only [r]; grind only
        rw [posPart_of_nonneg harg_nn, h1mu_r] at hpt
        have hlam_gt_pow : (1 + -(((a + 1) * u) / a)) ^ wd < lam ^ wd :=
          sb_lt_of_le_of_lt hpt hr_lt_lam
        have hlam_gt : (a - (a + 1) * u) / a < lam := by
          have hbase := rat_lt_of_pow_lt_pow harg_nn (by grind only) hlam_gt_pow
          have heq : 1 + -(((a + 1) * u) / a) = (a - (a + 1) * u) / a := by
            have ha_ne : a ≠ 0 := by grind only
            have hneg2 : 1 + -(((a + 1) * u) / a) = 1 - ((a + 1) * u) / a := by grind only
            rw [hneg2, sb_sub_div ha_ne, Rat.one_mul]
          rw [← heq]; exact hbase
        have hden_fl_pos : 0 < a + (a + 1) * u := by
          have := Rat.mul_pos (by grind only : 0 < a + 1) hu0
          grind only
        have h2mlam_pos : 0 < 2 - lam := by grind only
        have hmono_fl : (2 * (1 - lam)) / (2 - lam) < (2 * (a + 1) * u) / (a + (a + 1) * u) := by
          rw [rat_div_lt_iff h2mlam_pos]
          apply rat_lt_of_mul_lt_mul_left (by grind only : 0 ≤ a + (a + 1) * u)
          have hrhs_c : (a + (a + 1) * u) * (((2 * (a + 1) * u) / (a + (a + 1) * u)) * (2 - lam)) =
              (2 * (a + 1) * u) * (2 - lam) := by
            have hne : a + (a + 1) * u ≠ 0 := by grind only
            have hassoc : (a + (a + 1) * u) * (((2 * (a + 1) * u) / (a + (a + 1) * u)) * (2 - lam)) =
                (((2 * (a + 1) * u) / (a + (a + 1) * u)) * (a + (a + 1) * u)) * (2 - lam) := by grind only
            rw [hassoc, rat_div_mul_cancel hne]
          rw [hrhs_c]
          have h1 : a - (a + 1) * u < a * lam := by
            have hm := rat_mul_lt_mul_left hlam_gt ha0
            have ha_ne : a ≠ 0 := by grind only
            have hcan : a * ((a - (a + 1) * u) / a) = a - (a + 1) * u := by
              rw [Rat.mul_comm, rat_div_mul_cancel ha_ne]
            rw [hcan] at hm; exact hm
          grind only
        exact sb_lt_of_le_of_lt hnu_hyp hmono_fl
      -- Split into `wn ≤ wd` (`1 ≤ a`, Case B) vs `wd ≤ wn` (`a ≤ 1`, Case A):
      by_cases hB : wn ≤ wd
      · -- Case B (`wn ≤ wd`, `1 ≤ a`):
        have ha_ge1 : 1 ≤ a := (rat_le_div_iff hwn_pos).mpr (by rw [Rat.one_mul]; exact_mod_cast hB)
        -- `1 - mu > r * (1 + a * u)` via `power_tangent_convex`:
        have h1mmu_gt : r * (1 + a * u) < 1 - mu := by
          have hpt1 := power_tangent_convex (q := wn) (p := wd) hwn1 hB (s := u) (by grind only)
          change posPart (1 + a * u) ^ wn ≤ (1 + u) ^ wd at hpt1
          have hau_nn : 0 ≤ 1 + a * u := by
            have := Rat.mul_pos ha0 hu0; grind only
          rw [posPart_of_nonneg hau_nn] at hpt1
          have hm := rat_mul_le_mul_left hpt1 (rat_pow_nonneg (by grind only : 0 ≤ r) wn)
          rw [← rat_mul_pow r (1 + a * u) wn] at hm
          exact rat_lt_of_pow_lt_pow (Rat.mul_nonneg (by grind only) hau_nn) (by grind only)
            (sb_lt_of_le_of_lt hm hstar1)
        by_cases hgap : (a + 1) * u ≤ a
        · -- Subcase B1 (`1 ≤ a`, `(a + 1) * u ≤ a`):
          let fl := (2 * (a + 1) * u) / (a + (a + 1) * u)
          have hnu_lt_fl : nu < fl := hfl_bound hgap
          have hfl_pos : 0 < fl := sb_lt_trans hnu0 hnu_lt_fl
          have hfl_ne : fl ≠ 0 := by grind only
          have hs2_B1 : τ * (1 - a / ((a + 1) * (1 + u))) < mu := by
            let s2 := 1 - a / ((a + 1) * (1 + u))
            by_cases hs2_pos : 0 < s2
            · have hnu_wd : nu ^ wd < fl ^ wd := rat_pow_lt_pow (by grind only) hnu_lt_fl hwd1
              have hm_fl := rat_mul_lt_mul_right hnu_wd (rat_pow_pos hmu0 wn)
              have hτ_lt_fl : τ ^ (wn + wd) < fl ^ wd * mu ^ wn := sb_lt_of_le_of_lt hblue hm_fl
              rw [rat_pow_add τ wn wd] at hτ_lt_fl
              have hfl_wd_pos : 0 < fl ^ wd := rat_pow_pos hfl_pos wd
              have hdiv_fl : τ ^ wn * (τ / fl) ^ wd < mu ^ wn := by
                rw [rat_div_pow τ fl hfl_ne wd]
                apply rat_lt_of_mul_lt_mul_left (by grind only : 0 ≤ fl ^ wd)
                have hflw_ne : fl ^ wd ≠ 0 := by grind only
                have hlhs : fl ^ wd * (τ ^ wn * (τ ^ wd / fl ^ wd)) = τ ^ wn * τ ^ wd := by
                  have hassoc : fl ^ wd * (τ ^ wn * (τ ^ wd / fl ^ wd)) =
                      τ ^ wn * ((τ ^ wd / fl ^ wd) * fl ^ wd) := by grind only
                  rw [hassoc, rat_div_mul_cancel hflw_ne]
                rw [hlhs]; grind only
              have hτ_div_fl : τ / fl = 1 + -(1 / ((a + 1) * (1 + u))) := by
                dsimp only [fl]; rw [hτ_eq]; exact wb_id_B1_div ha0 hu0
              have h1ps_nn : 0 ≤ 1 + -(1 / ((a + 1) * (1 + u))) := by
                rw [← hτ_div_fl]; exact rat_div_nonneg (by grind only) hfl_pos
              have hpt2 := power_tangent_convex (q := wn) (p := wd) hwn1 hB
                (s := -(1 / ((a + 1) * (1 + u)))) h1ps_nn
              have hs2_eq : 1 + ((wd : Rat) / (wn : Rat)) * (-(1 / ((a + 1) * (1 + u)))) = s2 := by
                dsimp only [s2]
                change 1 + a * (-(1 / ((a + 1) * (1 + u)))) = 1 - a / ((a + 1) * (1 + u))
                have h4 : (a + 1) * (1 + u) ≠ 0 := by
                  have := Rat.mul_pos (by grind only : 0 < a + 1) h1pu_pos; grind only
                have hm_neg : a * (-(1 / ((a + 1) * (1 + u)))) = -(a * (1 / ((a + 1) * (1 + u)))) := by grind only
                rw [hm_neg, sb_mul_div_assoc h4, Rat.mul_one]; grind only
              rw [← hτ_div_fl, hs2_eq, posPart_of_nonneg (by grind only)] at hpt2
              have hm_τ := rat_mul_le_mul_left hpt2 (rat_pow_nonneg (by grind only : 0 ≤ τ) wn)
              rw [← rat_mul_pow τ s2 wn] at hm_τ
              exact rat_lt_of_pow_lt_pow (Rat.mul_nonneg (by grind only) (by grind only)) (by grind only)
                (sb_lt_of_le_of_lt hm_τ hdiv_fl)
            · have hle0 : τ * s2 ≤ 0 :=
                rat_mul_nonpos_of_nonneg_of_nonpos (by grind only) (by grind only)
              exact sb_lt_of_le_of_lt hle0 hmu0
          have hsum_gt1 : 1 < r * (1 + a * u) + τ * (1 - a / ((a + 1) * (1 + u))) := by
            have hden_pos : 0 < (a + 1) * ((1 + u) * (1 + u)) :=
              Rat.mul_pos (by grind only) (Rat.mul_pos h1pu_pos h1pu_pos)
            apply rat_lt_of_mul_lt_mul_left (by grind only : 0 ≤ (a + 1) * ((1 + u) * (1 + u)))
            have hdiff : (a + 1) * ((1 + u) * (1 + u)) *
                (r * (1 + a * u) + τ * (1 - a / ((a + 1) * (1 + u))) - 1) =
                u * ((a + 1) * (1 + u) * (1 + u) * (a - 1 - a * u) + 2 + 2 * (a + 1) * u) := by
              dsimp only [r]; rw [hτ_eq]; exact wb_id_B1_diff ha0 hu0
            have hq_pos := Rat.mul_pos hu0 (qB1_pos ha_ge1 hu0 hu1 hgap)
            grind only
          grind only
        · -- Subcase B2 (`1 ≤ a`, `a ≤ (a + 1) * u`):
          have hgap2 : a ≤ (a + 1) * u := by grind only
          have hs2_B2 : τ * (1 + a * (τ - 1)) < mu := by
            let s2 := 1 + a * (τ - 1)
            by_cases hs2_pos : 0 < s2
            · have hnu_wd_lt1 : nu ^ wd < 1 := by
                have hp := rat_pow_lt_pow (by grind only) hnu1 hwd1
                rw [rat_one_pow] at hp; exact hp
              have hm1 := rat_mul_lt_mul_right hnu_wd_lt1 (rat_pow_pos hmu0 wn)
              rw [Rat.one_mul] at hm1
              have hτ_lt_mu : τ ^ wn * τ ^ wd < mu ^ wn := by
                rw [← rat_pow_add τ wn wd]; exact sb_lt_of_le_of_lt hblue hm1
              have hpt2 := power_tangent_convex (q := wn) (p := wd) hwn1 hB (s := τ - 1) (by grind only)
              have hs2_eq : 1 + ((wd : Rat) / (wn : Rat)) * (τ - 1) = s2 := rfl
              rw [hs2_eq, posPart_of_nonneg (by grind only),
                  show 1 + (τ - 1) = τ by grind only] at hpt2
              have hm_τ := rat_mul_le_mul_left hpt2 (rat_pow_nonneg (by grind only : 0 ≤ τ) wn)
              rw [← rat_mul_pow τ s2 wn] at hm_τ
              exact rat_lt_of_pow_lt_pow (Rat.mul_nonneg (by grind only) (by grind only)) (by grind only)
                (sb_lt_of_le_of_lt hm_τ hτ_lt_mu)
            · have hle0 : τ * s2 ≤ 0 :=
                rat_mul_nonpos_of_nonneg_of_nonpos (by grind only) (by grind only)
              exact sb_lt_of_le_of_lt hle0 hmu0
          have hsum_gt1 : 1 < r * (1 + a * u) + τ * (1 + a * (τ - 1)) := by
            apply rat_lt_of_mul_lt_mul_left (by have := Rat.mul_pos h1pu_pos h1pu_pos; grind only : 0 ≤ (1 + u) * (1 + u))
            have hdiff : ((1 + u) * (1 + u)) * (r * (1 + a * u) + τ * (1 + a * (τ - 1)) - 1) =
                u * ((1 + u) * (1 + u) * (a - 1 - a * u) + 2 * (1 + u - a + a * u)) := by
              dsimp only [r]; rw [hτ_eq]; exact wb_id_B2_diff hu0
            have hq_pos := Rat.mul_pos hu0 (qB2_pos ha_ge1 hu0 hu1 hgap2)
            grind only
          grind only
      · -- Case A (`wd < wn`, hence `wd ≤ wn` and `a ≤ 1`):
        have hA : wd ≤ wn := by omega
        have ha1 : a ≤ 1 := (rat_div_le_iff hwn_pos).mpr (by rw [Rat.one_mul]; exact_mod_cast hA)
        have hdenA_pos : 0 < 1 + (1 - a) * u := by
          have := Rat.mul_nonneg (by grind only : 0 ≤ 1 - a) (by grind only : 0 ≤ u)
          grind only
        have hdenA_ne : 1 + (1 - a) * u ≠ 0 := by grind only
        -- `1 - mu > r * ((1 + u) / (1 + (1 - a) * u))` via `power_tangent_concave` on `wn - wd`:
        have h1mmu_gt : r * ((1 + u) / (1 + (1 - a) * u)) < 1 - mu := by
          have hpow_A : ((1 + u) / (1 + (1 - a) * u)) ^ wn ≤ (1 + u) ^ wd := by
            by_cases heq_w : wd = wn
            · subst heq_w
              have ha_eq1 : a = 1 := by dsimp only [a]; rw [sb_div_eq_iff hwd_ne, Rat.one_mul]
              have h1 : (1 + u) / (1 + (1 - a) * u) = 1 + u := by
                rw [ha_eq1, sb_div_eq_iff (by grind only)]; grind only
              rw [h1]; exact Rat.le_refl
            · have hk_pos : 1 ≤ wn - wd := by omega
              have hk_le : wn - wd ≤ wn := by omega
              have hpt := power_tangent_concave (q := wn - wd) (p := wn) hk_pos hk_le (τ := u) (by grind only)
              have hratio_eq : (((wn - wd : Nat) : Rat) / (wn : Rat)) * u = (1 - a) * u := by
                have hc : ((wn - wd : Nat) : Rat) + (wd : Rat) = (wn : Rat) := by
                  exact_mod_cast (by omega : (wn - wd) + wd = wn)
                have hsub_eq : (((wn - wd : Nat) : Rat) / (wn : Rat)) = 1 - a := by
                  dsimp only [a]; rw [sb_sub_div hwn_ne, sb_div_eq_div_iff hwn_ne hwn_ne]; grind only
                rw [hsub_eq]
              rw [hratio_eq] at hpt
              rw [rat_div_pow (1 + u) (1 + (1 - a) * u) hdenA_ne wn,
                  rat_div_le_iff (rat_pow_pos hdenA_pos wn)]
              have hsplit_wn : wn = (wn - wd) + wd := by omega
              conv => lhs; rw [hsplit_wn, rat_pow_add (1 + u) (wn - wd) wd]
              have hm := rat_mul_le_mul_left hpt (rat_pow_nonneg (by grind only : 0 ≤ 1 + u) wd)
              grind only
          have hm := rat_mul_le_mul_left hpow_A (rat_pow_nonneg (by grind only : 0 ≤ r) wn)
          rw [← rat_mul_pow r ((1 + u) / (1 + (1 - a) * u)) wn] at hm
          exact rat_lt_of_pow_lt_pow
            (Rat.mul_nonneg (by grind only) (rat_div_nonneg (by grind only) hdenA_pos))
            (by grind only)
            (sb_lt_of_le_of_lt hm hstar1)
        by_cases hgap : (a + 1) * u ≤ a
        · -- Subcase A1 (`a ≤ 1`, `(a + 1) * u ≤ a`):
          let fl := (2 * (a + 1) * u) / (a + (a + 1) * u)
          have hnu_lt_fl : nu < fl := hfl_bound hgap
          have hfl_pos : 0 < fl := sb_lt_trans hnu0 hnu_lt_fl
          have hfl_ne : fl ≠ 0 := by grind only
          let s2 := (a + (a + 1) * u) / (2 * a + (a + 1) * u)
          have hden2_pos : 0 < 2 * a + (a + 1) * u := by
            have := Rat.mul_pos (by grind only : 0 < a + 1) hu0; grind only
          have hden2_ne : 2 * a + (a + 1) * u ≠ 0 := by grind only
          have hnum2_pos : 0 < a + (a + 1) * u := by
            have := Rat.mul_pos (by grind only : 0 < a + 1) hu0; grind only
          have hnum2_ne : a + (a + 1) * u ≠ 0 := by grind only
          have hs2_A1 : τ * s2 < mu := by
            have hnu_wd : nu ^ wd < fl ^ wd := rat_pow_lt_pow (by grind only) hnu_lt_fl hwd1
            have hm_fl := rat_mul_lt_mul_right hnu_wd (rat_pow_pos hmu0 wn)
            have hτ_lt_fl : τ ^ (wn + wd) < fl ^ wd * mu ^ wn := sb_lt_of_le_of_lt hblue hm_fl
            rw [rat_pow_add τ wn wd] at hτ_lt_fl
            have hfl_wd_pos : 0 < fl ^ wd := rat_pow_pos hfl_pos wd
            have hdiv_fl : τ ^ wn * (τ / fl) ^ wd < mu ^ wn := by
              rw [rat_div_pow τ fl hfl_ne wd]
              apply rat_lt_of_mul_lt_mul_left (by grind only : 0 ≤ fl ^ wd)
              have hflw_ne : fl ^ wd ≠ 0 := by grind only
              have hlhs : fl ^ wd * (τ ^ wn * (τ ^ wd / fl ^ wd)) = τ ^ wn * τ ^ wd := by
                have hassoc : fl ^ wd * (τ ^ wn * (τ ^ wd / fl ^ wd)) =
                    τ ^ wn * ((τ ^ wd / fl ^ wd) * fl ^ wd) := by grind only
                rw [hassoc, rat_div_mul_cancel hflw_ne]
              rw [hlhs]; grind only
            have hfl_div_τ : fl / τ = 1 + 1 / (a + (a + 1) * u) := by
              dsimp only [fl]; rw [hτ_eq]; exact wb_id_A1_div ha0 hu0
            have hpt2 := power_tangent_concave (q := wd) (p := wn) hwd1 hA
              (τ := 1 / (a + (a + 1) * u))
              (by have := rat_div_pos (by grind only : (0 : Rat) < 1) hnum2_pos; grind only)
            rw [← hfl_div_τ] at hpt2
            have hrhs_pt : 1 + ((wd : Rat) / (wn : Rat)) * (1 / (a + (a + 1) * u)) = 1 / s2 :=
              wb_id_A1_s2 ha0 hu0
            rw [hrhs_pt] at hpt2
            have hs2_pos : 0 < s2 := rat_div_pos hnum2_pos hden2_pos
            have hs2_ne : s2 ≠ 0 := by grind only
            have hs2_pow : s2 ^ wn ≤ (τ / fl) ^ wd := by
              rw [rat_div_pow 1 s2 hs2_ne wn, rat_one_pow] at hpt2
              rw [rat_div_pow fl τ (by grind only) wd] at hpt2
              rw [rat_div_pow τ fl hfl_ne wd, rat_le_div_iff hfl_wd_pos]
              have hm1 := (rat_le_div_iff (rat_pow_pos hs2_pos wn)).mp hpt2
              have hτwd_pos : 0 < τ ^ wd := rat_pow_pos hτ0 wd
              have hτwd_ne : τ ^ wd ≠ 0 := by grind only
              have hm2 := rat_mul_le_mul_left hm1 (by grind only : 0 ≤ τ ^ wd)
              have hcan : τ ^ wd * ((fl ^ wd / τ ^ wd) * s2 ^ wn) = fl ^ wd * s2 ^ wn := by
                have hassoc : τ ^ wd * ((fl ^ wd / τ ^ wd) * s2 ^ wn) =
                    ((fl ^ wd / τ ^ wd) * τ ^ wd) * s2 ^ wn := by grind only
                rw [hassoc, rat_div_mul_cancel hτwd_ne]
              rw [hcan, Rat.mul_one] at hm2
              grind only
            have hm_τ := rat_mul_le_mul_left hs2_pow (rat_pow_nonneg (by grind only : 0 ≤ τ) wn)
            rw [← rat_mul_pow τ s2 wn] at hm_τ
            exact rat_lt_of_pow_lt_pow (Rat.mul_nonneg (by grind only) (by grind only)) (by grind only)
              (sb_lt_of_le_of_lt hm_τ hdiv_fl)
          have hsum_gt1 : 1 < r * ((1 + u) / (1 + (1 - a) * u)) + τ * s2 := by
            have hD_pos : 0 < (1 + u) * (1 + (1 - a) * u) * (2 * a + (a + 1) * u) :=
              Rat.mul_pos (Rat.mul_pos h1pu_pos hdenA_pos) hden2_pos
            apply rat_lt_of_mul_lt_mul_left (by grind only : 0 ≤ (1 + u) * (1 + (1 - a) * u) * (2 * a + (a + 1) * u))
            have hdiff : ((1 + u) * (1 + (1 - a) * u) * (2 * a + (a + 1) * u)) *
                (r * ((1 + u) / (1 + (1 - a) * u)) + τ * s2 - 1) =
                u * ((1 + u) * (2 * a + (a + 1) * u) * (a - 1 - u) +
                  2 * (1 + (1 - a) * u) * (a + (a + 1) * u)) := by
              dsimp only [r, s2]; rw [hτ_eq]; exact wb_id_A1_diff ha0 ha1 hu0
            have hq_pos := Rat.mul_pos hu0 (qA1_pos ha0 ha1 hu0 hu1 hgap)
            grind only
          grind only
        · -- Subcase A2 (`a ≤ 1`, `a ≤ (a + 1) * u`):
          have hgap2 : a ≤ (a + 1) * u := by grind only
          let s2 := (2 * u) / (2 * u + a * (1 - u))
          have hden2_pos : 0 < 2 * u + a * (1 - u) := by
            have := Rat.mul_pos ha0 (by grind only : 0 < 1 - u); grind only
          have hden2_ne : 2 * u + a * (1 - u) ≠ 0 := by grind only
          have hs2_pos : 0 < s2 := rat_div_pos (by grind only) hden2_pos
          have hs2_ne : s2 ≠ 0 := by grind only
          have hs2_A2 : τ * s2 < mu := by
            have hnu_wd_lt1 : nu ^ wd < 1 := by
              have hp := rat_pow_lt_pow (by grind only) hnu1 hwd1
              rw [rat_one_pow] at hp; exact hp
            have hm1 := rat_mul_lt_mul_right hnu_wd_lt1 (rat_pow_pos hmu0 wn)
            rw [Rat.one_mul] at hm1
            have hτ_lt_mu : τ ^ wn * τ ^ wd < mu ^ wn := by
              rw [← rat_pow_add τ wn wd]; exact sb_lt_of_le_of_lt hblue hm1
            have hinv_τ : 1 / τ = 1 + (1 - u) / (2 * u) := by
              rw [hτ_eq]; exact wb_id_A2_inv hu0
            have hpt2 := power_tangent_concave (q := wd) (p := wn) hwd1 hA
              (τ := (1 - u) / (2 * u))
              (by have := rat_div_pos (by grind only : 0 < 1 - u) (by grind only : 0 < 2 * u); grind only)
            rw [← hinv_τ] at hpt2
            have hrhs_pt : 1 + ((wd : Rat) / (wn : Rat)) * ((1 - u) / (2 * u)) = 1 / s2 :=
              wb_id_A2_s2 ha0 hu0 hu1
            rw [hrhs_pt, rat_div_pow 1 τ (by grind only) wd,
                rat_div_pow 1 s2 hs2_ne wn, rat_one_pow, rat_one_pow] at hpt2
            have hs2_pow : s2 ^ wn ≤ τ ^ wd := by
              rw [rat_le_div_iff (rat_pow_pos hs2_pos wn)] at hpt2
              have hτwd_pos : 0 < τ ^ wd := rat_pow_pos hτ0 wd
              have hτwd_ne : τ ^ wd ≠ 0 := by grind only
              have hm2 := rat_mul_le_mul_left hpt2 (by grind only : 0 ≤ τ ^ wd)
              have hcan : τ ^ wd * ((1 / τ ^ wd) * s2 ^ wn) = s2 ^ wn := by
                have hassoc : τ ^ wd * ((1 / τ ^ wd) * s2 ^ wn) =
                    ((1 / τ ^ wd) * τ ^ wd) * s2 ^ wn := by grind only
                rw [hassoc, rat_div_mul_cancel hτwd_ne, Rat.one_mul]
              rw [hcan, Rat.mul_one] at hm2
              exact hm2
            have hm_τ := rat_mul_le_mul_left hs2_pow (rat_pow_nonneg (by grind only : 0 ≤ τ) wn)
            rw [← rat_mul_pow τ s2 wn] at hm_τ
            exact rat_lt_of_pow_lt_pow (Rat.mul_nonneg (by grind only) (by grind only)) (by grind only)
              (sb_lt_of_le_of_lt hm_τ hτ_lt_mu)
          have hsum_gt1 : 1 < r * ((1 + u) / (1 + (1 - a) * u)) + τ * s2 := by
            have hD_pos : 0 < (1 + u) * (1 + (1 - a) * u) * (2 * u + a * (1 - u)) :=
              Rat.mul_pos (Rat.mul_pos h1pu_pos hdenA_pos) hden2_pos
            apply rat_lt_of_mul_lt_mul_left (by grind only : 0 ≤ (1 + u) * (1 + (1 - a) * u) * (2 * u + a * (1 - u)))
            have hdiff : ((1 + u) * (1 + (1 - a) * u) * (2 * u + a * (1 - u))) *
                (r * ((1 + u) / (1 + (1 - a) * u)) + τ * s2 - 1) =
                u * ((1 + u) * (2 * u + a * (1 - u)) * (a - 1 - u) +
                  4 * u * (1 + (1 - a) * u)) := by
              dsimp only [r, s2]; rw [hτ_eq]; exact wb_id_A2_diff ha0 ha1 hu0 hu1
            have hq_pos := Rat.mul_pos hu0 (qA2_pos ha0 ha1 hu0 hu1 hgap2)
            grind only
          grind only

/-- **Main Open Problem 3b Resolution, Part I (`weighted_book_hyperbola_lower_barrier`, Kim–Liu line 984):**
    For **every** admissible pair `(σ, τ)` derivable by an arbitrary finite tree of Erdős–Szekeres,
    symmetry, monotonicity, cone interpolation, and Weighted-Book Corollary 4.3 + Lemma 4.6
    (`IsBelowKappa`) with iterated off-diagonal page reuse (`WeightedBookDeriv σ τ`):
    1. `(2 - σ) * (2 - τ) ≥ 2` (equivalently `σ + τ - (σ * τ) / 2 ≤ 1`),
    2. Any diagonal pair base `B_pair > 0` with `1 ≤ B_pair * σ * τ` satisfies
       `4 * B_pair ^ 2 - 12 * B_pair + 1 ≥ 0` and `(2914 : Rat) / 1000 < B_pair` ($B_{\mathrm{pair}} > \frac{3 + 2\sqrt{2}}{2} > 2.914$),
    3. Any final diagonal Corollary 4.3 step at `p = 1 / 2` (`IsBelowKappa (1/2) mu wn wd lam`,
       `lam ≤ σ`, `0 < nu ≤ τ`, `1 ≤ B ^ (wn + wd) * (lam ^ wd * (nu ^ wd * mu ^ wn))`, `0 < B`)
       satisfies `(14 : Rat) / 5 < B` ($B > 2.80$). -/
theorem weighted_book_hyperbola_lower_barrier {σ τ : Rat} (h : WeightedBookDeriv σ τ) :
    2 ≤ (2 - σ) * (2 - τ) ∧
    (∀ B_pair : Rat, 0 < B_pair → 1 ≤ B_pair * (σ * τ) →
      0 ≤ 4 * (B_pair * B_pair) - 12 * B_pair + 1 ∧ (2914 : Rat) / 1000 < B_pair) ∧
    (∀ (B mu lam nu : Rat) (wn wd : Nat),
      0 < B →
      IsBelowKappa ((1 : Rat) / 2) mu wn wd lam →
      lam ≤ σ → 0 < nu → nu ≤ τ →
      1 ≤ B ^ (wn + wd) * (lam ^ wd * (nu ^ wd * mu ^ wn)) →
      (14 : Rat) / 5 < B) := by
  obtain ⟨hσ0, hσ1, hτ0, hτ1, hhyp⟩ := weightedBookDeriv_hyperbola h
  refine ⟨hhyp, ?_, ?_⟩
  · intro B_pair hB0 hB_ge
    let x := σ * τ
    have hx0 : 0 < x := Rat.mul_pos hσ0 hτ0
    have hx1 : x < 1 := by
      have hm := rat_mul_lt_mul_left hτ1 hσ0
      grind only
    have hsum_le : σ + τ ≤ 1 + x / 2 := by dsimp only [x]; grind only
    have h4x_le : 4 * x ≤ (σ + τ) * (σ + τ) := by
      have hsq : 0 ≤ (σ - τ) * (σ - τ) := rat_sq_nonneg (σ - τ)
      dsimp only [x]; grind only
    have hsum_sq : (σ + τ) * (σ + τ) ≤ (1 + x / 2) * (1 + x / 2) :=
      rat_mul_le_mul hsum_le hsum_le (by grind only) (by grind only)
    have hx_quad : 0 ≤ x * x - 12 * x + 4 := by grind only
    have hx_lt_half : x < (1 : Rat) / 2 := by
      have hxx_lt1 : x * x < 1 := by
        have hm := rat_mul_lt_mul_left hx1 hx0; grind only
      grind only
    let y := 1 / B_pair
    have hy0 : 0 < y := rat_div_pos (by grind only) hB0
    have hy_le_x : y ≤ x := (rat_div_le_iff hB0).mpr (by grind only)
    have h6y_ge : 6 - x ≤ 6 - y := by grind only
    have h6_sq : 32 ≤ (6 - y) * (6 - y) := by
      have h1 : 32 ≤ (6 - x) * (6 - x) := by grind only
      have h2 : (6 - x) * (6 - x) ≤ (6 - y) * (6 - y) :=
        rat_mul_le_mul h6y_ge h6y_ge (by grind only) (by grind only)
      exact Rat.le_trans h1 h2
    have hB_quad : 0 ≤ 4 * (B_pair * B_pair) - 12 * B_pair + 1 := by
      have h4y : 0 ≤ 4 - 12 * y + y * y := by grind only
      have hm := rat_mul_le_mul_left h4y (Rat.mul_nonneg (by grind only : 0 ≤ B_pair) (by grind only : 0 ≤ B_pair))
      have hEq : (B_pair * B_pair) * (4 - 12 * y + y * y) =
          4 * (B_pair * B_pair) - 12 * B_pair + 1 := by
        dsimp only [y]
        have hB_ne : B_pair ≠ 0 := by grind only
        grind only
      rw [hEq, Rat.mul_zero] at hm; exact hm
    have hB_gt2 : 2 < B_pair := by
      have hm := rat_mul_lt_mul_left hx_lt_half hB0
      grind only
    have hB_gt_2914 : (2914 : Rat) / 1000 < B_pair := by
      exact Classical.byContradiction fun hle => by
        have h2B_le : 2 * B_pair - 3 ≤ (2828 : Rat) / 1000 := by grind only
        have h2B_nn : 0 ≤ 2 * B_pair - 3 := by grind only
        have hsq_le : (2 * B_pair - 3) * (2 * B_pair - 3) ≤ ((2828 : Rat) / 1000) * ((2828 : Rat) / 1000) :=
          rat_mul_le_mul h2B_le h2B_le h2B_nn (by grind only)
        have hsq_ge8 : 8 ≤ (2 * B_pair - 3) * (2 * B_pair - 3) := by grind only
        grind only
    exact ⟨hB_quad, hB_gt_2914⟩
  · intro B mu lam nu wn wd hB0 hkap hlam_s hnu0 hnu_t hB_ineq
    obtain ⟨_, _, hmu0, hmu1, hlam0, hwn1, hwd1⟩ := isBelowKappa_params hkap
    have hkap0 := isBelowKappa_lt_zero_eta hkap
    clear hkap h
    have hlam1 : lam < 1 := sb_lt_of_le_of_lt hlam_s hσ1
    have hnu_hyp : nu ≤ (2 * (1 - lam)) / (2 - lam) := by
      have hm := rat_mul_le_mul (by grind only : 2 - σ ≤ 2 - lam) (by grind only : 2 - τ ≤ 2 - nu)
        (by grind only) (by grind only)
      have h2 := Rat.le_trans hhyp hm
      rw [rat_le_div_iff (by grind only : 0 < 2 - lam)]
      grind only
    have hnu2_le : nu ^ 2 ≤ 1 - lam := by
      have h1 : nu ^ 2 ≤ ((2 * (1 - lam)) / (2 - lam)) ^ 2 :=
        rat_pow_le_pow (by grind only) hnu_hyp 2
      have h2 : ((2 * (1 - lam)) / (2 - lam)) ^ 2 ≤ 1 - lam := by
        rw [rat_div_pow (2 * (1 - lam)) (2 - lam) (by grind only) 2,
            rat_div_le_iff (rat_pow_pos (by grind only : 0 < 2 - lam) 2)]
        simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
        have hsq : 0 ≤ (1 - lam) * (lam * lam) :=
          Rat.mul_nonneg (by grind only) (Rat.mul_nonneg (by grind only) (by grind only))
        grind only
      exact Rat.le_trans h1 h2
    have hnu8_le : nu ^ 8 ≤ (1 - lam) ^ 4 := by
      have h8 : 8 = 2 * 4 := rfl
      rw [h8, rat_pow_mul nu 2 4]
      exact rat_pow_le_pow (rat_pow_nonneg (by grind only) 2) hnu2_le 4
    -- `lam^3 * (1 - lam)^4 ≤ 3^3 * 4^4 / 7^7 = 6912 / 823543`:
    have hlam34 : lam ^ 3 * (1 - lam) ^ 4 ≤ (6912 : Rat) / 823543 := by
      have ham := am_gm_two_blocks (a := 3) (b := 4) (by decide)
        (x := lam / 3) (y := (1 - lam) / 4) (by grind only) (by grind only)
      have hmean : (((3 : Nat) : Rat) * (lam / 3) + ((4 : Nat) : Rat) * ((1 - lam) / 4)) /
          ((3 + 4 : Nat) : Rat) = (1 : Rat) / 7 := by
        have hc3 : ((3 : Nat) : Rat) = 3 := by exact_mod_cast rfl
        have hc4 : ((4 : Nat) : Rat) = 4 := by exact_mod_cast rfl
        have hc7 : ((3 + 4 : Nat) : Rat) = 7 := by exact_mod_cast rfl
        rw [hc3, hc4, hc7]; grind only
      rw [hmean, rat_div_pow lam 3 (by grind only) 3,
          rat_div_pow (1 - lam) 4 (by grind only) 4,
          rat_div_pow 1 7 (by grind only) 7, rat_one_pow] at ham
      have h3p : (3 : Rat) ^ 3 = 27 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind only
      have h4p : (4 : Rat) ^ 4 = 256 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind only
      have h7p : (7 : Rat) ^ 7 = 823543 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind only
      rw [h3p, h4p, h7p] at ham
      grind only
    -- `(1 - mu)^5 * mu^8 ≤ 5^5 * 8^8 / 13^13`:
    have hmu58 : (1 - mu) ^ 5 * mu ^ 8 ≤ ((5 ^ 5 * 8 ^ 8 : Nat) : Rat) / ((13 ^ 13 : Nat) : Rat) := by
      have ham := am_gm_two_blocks (a := 5) (b := 8) (by decide)
        (x := (1 - mu) / 5) (y := mu / 8) (by grind only) (by grind only)
      have hmean : (((5 : Nat) : Rat) * ((1 - mu) / 5) + ((8 : Nat) : Rat) * (mu / 8)) /
          ((5 + 8 : Nat) : Rat) = (1 : Rat) / 13 := by
        have hc5 : ((5 : Nat) : Rat) = 5 := by exact_mod_cast rfl
        have hc8 : ((8 : Nat) : Rat) = 8 := by exact_mod_cast rfl
        have hc13 : ((5 + 8 : Nat) : Rat) = 13 := by exact_mod_cast rfl
        rw [hc5, hc8, hc13]; grind only
      rw [hmean, rat_div_pow (1 - mu) 5 (by grind only) 5,
          rat_div_pow mu 8 (by grind only) 8,
          rat_div_pow 1 13 (by grind only) 13, rat_one_pow] at ham
      have hc5p : ((5 : Rat) ^ 5) = ((5 ^ 5 : Nat) : Rat) := by exact_mod_cast rfl
      have hc8p : ((8 : Rat) ^ 8) = ((8 ^ 8 : Nat) : Rat) := by exact_mod_cast rfl
      have hc13p : ((13 : Rat) ^ 13) = ((13 ^ 13 : Nat) : Rat) := by exact_mod_cast rfl
      have hcprod : ((5 ^ 5 * 8 ^ 8 : Nat) : Rat) = ((5 ^ 5 : Nat) : Rat) * ((8 ^ 8 : Nat) : Rat) := by
        exact_mod_cast rfl
      rw [hc5p, hc8p, hc13p] at ham
      have h58_pos : (0 : Rat) < ((5 ^ 5 : Nat) : Rat) * ((8 ^ 8 : Nat) : Rat) := by
        rw [← hcprod]; exact_mod_cast (by decide : 0 < 5 ^ 5 * 8 ^ 8)
      have hm := rat_mul_le_mul_right ham (by grind only : 0 ≤ ((5 ^ 5 : Nat) : Rat) * ((8 ^ 8 : Nat) : Rat))
      have hlhs : ((1 - mu) ^ 5 / ((5 ^ 5 : Nat) : Rat) * (mu ^ 8 / ((8 ^ 8 : Nat) : Rat))) *
          (((5 ^ 5 : Nat) : Rat) * ((8 ^ 8 : Nat) : Rat)) = (1 - mu) ^ 5 * mu ^ 8 := by
        have h5_ne : ((5 ^ 5 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by decide : 5 ^ 5 ≠ 0)
        have h8_ne : ((8 ^ 8 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by decide : 8 ^ 8 ≠ 0)
        grind only
      rw [hlhs, ← hcprod] at hm
      have hrhs : (1 / ((13 ^ 13 : Nat) : Rat)) * ((5 ^ 5 * 8 ^ 8 : Nat) : Rat) =
          ((5 ^ 5 * 8 ^ 8 : Nat) : Rat) / ((13 ^ 13 : Nat) : Rat) := by grind only
      rw [hrhs] at hm; exact hm
    -- Raise `1 ≤ B ^ (wn + wd) * (lam ^ wd * (nu ^ wd * mu ^ wn))` to the 8th power:
    have hp8 := rat_pow_le_pow (by grind only) hB_ineq 8
    rw [rat_one_pow, rat_mul_pow, rat_mul_pow, rat_mul_pow] at hp8
    -- Bound `(lam ^ wd) ^ 8 * ((nu ^ wd) ^ 8 * (mu ^ wn) ^ 8) < ((5 / 14) ^ 8) ^ (wn + wd)`:
    have hfac8_lt : (lam ^ wd) ^ 8 * ((nu ^ wd) ^ 8 * (mu ^ wn) ^ 8) <
        (((5 : Rat) / 14) ^ 8) ^ (wn + wd) := by
      have hlam_split : (lam ^ wd) ^ 8 = (lam ^ 3) ^ wd * (lam ^ wd) ^ 5 := by
        rw [← rat_pow_mul lam wd 8, ← rat_pow_mul lam 3 wd, ← rat_pow_mul lam wd 5,
            ← rat_pow_add lam (3 * wd) (wd * 5)]
        have hexp : wd * 8 = 3 * wd + wd * 5 := by omega
        rw [hexp]
      have hnu_swap : (nu ^ wd) ^ 8 = (nu ^ 8) ^ wd := by
        rw [← rat_pow_mul, Nat.mul_comm wd 8, rat_pow_mul]
      have hmu_swap : (mu ^ wn) ^ 8 = (mu ^ 8) ^ wn := by
        rw [← rat_pow_mul, Nat.mul_comm wn 8, rat_pow_mul]
      rw [hlam_split, hnu_swap, hmu_swap]
      have hkap5 : (lam ^ wd) ^ 5 < ((1 - mu) ^ wn * ((1 : Rat) / 2) ^ wd) ^ 5 :=
        rat_pow_lt_pow (rat_pow_nonneg (by grind only) wd) hkap0 (by decide : 1 ≤ 5)
      have h1 : (lam ^ 3) ^ wd * (nu ^ 8) ^ wd ≤ ((6912 : Rat) / 823543) ^ wd := by
        rw [← rat_mul_pow (lam ^ 3) (nu ^ 8) wd]
        have hm := rat_mul_le_mul_left hnu8_le (rat_pow_nonneg (by grind only : 0 ≤ lam) 3)
        exact rat_pow_le_pow (Rat.mul_nonneg (rat_pow_nonneg (by grind only) 3) (rat_pow_nonneg (by grind only) 8))
          (Rat.le_trans hm hlam34) wd
      have hpos_ln : 0 < (lam ^ 3) ^ wd * (nu ^ 8) ^ wd :=
        Rat.mul_pos (rat_pow_pos (rat_pow_pos hlam0 3) wd) (rat_pow_pos (rat_pow_pos hnu0 8) wd)
      have hpos_mu : 0 < (mu ^ 8) ^ wn := rat_pow_pos (rat_pow_pos hmu0 8) wn
      have hrearr1 : ((lam ^ 3) ^ wd * (lam ^ wd) ^ 5) * ((nu ^ 8) ^ wd * (mu ^ 8) ^ wn) =
          ((lam ^ 3) ^ wd * (nu ^ 8) ^ wd) * ((lam ^ wd) ^ 5 * (mu ^ 8) ^ wn) := by grind only
      rw [hrearr1]
      have hlt_step : ((lam ^ 3) ^ wd * (nu ^ 8) ^ wd) * ((lam ^ wd) ^ 5 * (mu ^ 8) ^ wn) <
          ((6912 : Rat) / 823543) ^ wd *
            ((((1 - mu) ^ wn * ((1 : Rat) / 2) ^ wd) ^ 5) * (mu ^ 8) ^ wn) := by
        have hm_a := rat_mul_lt_mul_right hkap5 hpos_mu
        have hm_b := rat_mul_lt_mul_left hm_a hpos_ln
        have hm_c := rat_mul_le_mul_right h1
          (Rat.mul_nonneg
            (rat_pow_nonneg
              (Rat.mul_nonneg
                (rat_pow_nonneg (by grind only : 0 ≤ 1 - mu) wn)
                (rat_pow_nonneg (by grind only : 0 ≤ (1 : Rat) / 2) wd))
              5)
            (sb_le_of_lt hpos_mu))
        exact sb_lt_of_lt_of_le hm_b hm_c
      have hrhs_rearr : ((6912 : Rat) / 823543) ^ wd *
          ((((1 - mu) ^ wn * ((1 : Rat) / 2) ^ wd) ^ 5) * (mu ^ 8) ^ wn) =
          (((6912 : Rat) / 823543) * (((1 : Rat) / 2) ^ 5)) ^ wd *
          ((1 - mu) ^ 5 * mu ^ 8) ^ wn := by
        rw [rat_mul_pow ((1 - mu) ^ wn) (((1 : Rat) / 2) ^ wd) 5,
            ← rat_pow_mul (1 - mu) wn 5, Nat.mul_comm wn 5, rat_pow_mul (1 - mu) 5 wn,
            ← rat_pow_mul ((1 : Rat) / 2) wd 5, Nat.mul_comm wd 5, rat_pow_mul ((1 : Rat) / 2) 5 wd,
            rat_mul_pow ((6912 : Rat) / 823543) (((1 : Rat) / 2) ^ 5) wd,
            rat_mul_pow ((1 - mu) ^ 5) (mu ^ 8) wn]
        grind only
      rw [hrhs_rearr] at hlt_step
      have hwd_base : ((6912 : Rat) / 823543) * (((1 : Rat) / 2) ^ 5) ≤ ((5 : Rat) / 14) ^ 8 := by
        have h2_5 : ((1 : Rat) / 2) ^ 5 = (1 : Rat) / 32 := by
          simp only [Rat.pow_succ, Rat.pow_zero]; grind only
        rw [h2_5, rat_div_pow 5 14 (by grind only) 8]
        have h5_8 : (5 : Rat) ^ 8 = ((5 ^ 8 : Nat) : Rat) := by exact_mod_cast rfl
        have h14_8 : (14 : Rat) ^ 8 = ((14 ^ 8 : Nat) : Rat) := by exact_mod_cast rfl
        rw [h5_8, h14_8]
        have hl : ((6912 : Rat) / 823543) * ((1 : Rat) / 32) = ((216 : Nat) : Rat) / ((823543 : Nat) : Rat) := by
          have hc1 : ((216 : Nat) : Rat) = 216 := by exact_mod_cast rfl
          have hc2 : ((823543 : Nat) : Rat) = 823543 := by exact_mod_cast rfl
          rw [hc1, hc2]; grind only
        rw [hl, rat_div_le_iff (by exact_mod_cast (by decide : 0 < 823543))]
        have h14_pos : (0 : Rat) < ((14 ^ 8 : Nat) : Rat) := by exact_mod_cast (by decide : 0 < 14 ^ 8)
        apply rat_le_of_mul_le_mul_left h14_pos
        have hr_c : ((14 ^ 8 : Nat) : Rat) * ((((5 ^ 8 : Nat) : Rat) / ((14 ^ 8 : Nat) : Rat)) * ((823543 : Nat) : Rat)) =
            ((5 ^ 8 * 823543 : Nat) : Rat) := by
          have hne : ((14 ^ 8 : Nat) : Rat) ≠ 0 := by grind only
          have hcm : ((5 ^ 8 * 823543 : Nat) : Rat) = ((5 ^ 8 : Nat) : Rat) * ((823543 : Nat) : Rat) := by exact_mod_cast rfl
          rw [hcm]; grind only
        have hl_c : ((14 ^ 8 : Nat) : Rat) * ((216 : Nat) : Rat) = ((14 ^ 8 * 216 : Nat) : Rat) := by exact_mod_cast rfl
        rw [hr_c, hl_c]
        exact_mod_cast (by decide : 14 ^ 8 * 216 ≤ 5 ^ 8 * 823543)
      have hwn_base : ((5 ^ 5 * 8 ^ 8 : Nat) : Rat) / ((13 ^ 13 : Nat) : Rat) ≤ ((5 : Rat) / 14) ^ 8 := by
        rw [rat_div_pow 5 14 (by grind only) 8]
        have h5_8 : (5 : Rat) ^ 8 = ((5 ^ 8 : Nat) : Rat) := by exact_mod_cast rfl
        have h14_8 : (14 : Rat) ^ 8 = ((14 ^ 8 : Nat) : Rat) := by exact_mod_cast rfl
        rw [h5_8, h14_8, rat_div_le_iff (by exact_mod_cast (by decide : 0 < 13 ^ 13))]
        have h14_pos : (0 : Rat) < ((14 ^ 8 : Nat) : Rat) := by exact_mod_cast (by decide : 0 < 14 ^ 8)
        apply rat_le_of_mul_le_mul_left h14_pos
        have hr_c : ((14 ^ 8 : Nat) : Rat) * ((((5 ^ 8 : Nat) : Rat) / ((14 ^ 8 : Nat) : Rat)) * ((13 ^ 13 : Nat) : Rat)) =
            ((5 ^ 8 * 13 ^ 13 : Nat) : Rat) := by
          have hne : ((14 ^ 8 : Nat) : Rat) ≠ 0 := by grind only
          have hcm : ((5 ^ 8 * 13 ^ 13 : Nat) : Rat) = ((5 ^ 8 : Nat) : Rat) * ((13 ^ 13 : Nat) : Rat) := by exact_mod_cast rfl
          rw [hcm]; grind only
        have hl_c : ((14 ^ 8 : Nat) : Rat) * ((5 ^ 5 * 8 ^ 8 : Nat) : Rat) =
            ((14 ^ 8 * (5 ^ 5 * 8 ^ 8) : Nat) : Rat) := by exact_mod_cast rfl
        rw [hr_c, hl_c]
        exact_mod_cast (by decide : 14 ^ 8 * (5 ^ 5 * 8 ^ 8) ≤ 5 ^ 8 * 13 ^ 13)
      have hp_wd := rat_pow_le_pow
        (Rat.mul_nonneg (by grind only) (rat_pow_nonneg (by grind only) 5)) hwd_base wd
      have hp_wn := rat_pow_le_pow
        (Rat.mul_nonneg (rat_pow_nonneg (by grind only) 5) (rat_pow_nonneg (by grind only) 8))
        (Rat.le_trans hmu58 hwn_base) wn
      have hm_comb := rat_mul_le_mul hp_wd hp_wn
        (rat_pow_nonneg (Rat.mul_nonneg (by grind only) (rat_pow_nonneg (by grind only) 5)) wd)
        (rat_pow_nonneg (rat_pow_nonneg (by grind only) 8) wn)
      rw [Nat.add_comm wn wd, rat_pow_add (((5 : Rat) / 14) ^ 8) wd wn]
      exact sb_lt_of_lt_of_le hlt_step hm_comb
    have hB8_pos : 0 < (B ^ (wn + wd)) ^ 8 := rat_pow_pos (rat_pow_pos hB0 _) 8
    have hlt_B := sb_lt_of_le_of_lt hp8 (rat_mul_lt_mul_left hfac8_lt hB8_pos)
    rw [← rat_pow_mul (((5 : Rat) / 14)) 8 (wn + wd), Nat.mul_comm 8 (wn + wd),
        rat_pow_mul (((5 : Rat) / 14)) (wn + wd) 8,
        ← rat_mul_pow (B ^ (wn + wd)) (((5 : Rat) / 14) ^ (wn + wd)) 8,
        ← rat_mul_pow B ((5 : Rat) / 14) (wn + wd),
        ← rat_pow_mul (B * ((5 : Rat) / 14)) (wn + wd) 8] at hlt_B
    have h1_lt : 1 < B * ((5 : Rat) / 14) := by
      have hp1 : (1 : Rat) ^ ((wn + wd) * 8) < (B * ((5 : Rat) / 14)) ^ ((wn + wd) * 8) := by
        rw [rat_one_pow]; exact hlt_B
      exact rat_lt_of_pow_lt_pow (by grind only) (Rat.mul_nonneg (by grind only) (by grind only)) hp1
    grind only

/-! ### Part 3B: Arbitrary $K$-Stage Retained-Set Weighted Descents & the Quadratic Envelope $\sigma^2 + \tau^2 \le 1$ -/

/-- Accumulated retained-set blue product `Q_s = ∏_{r < s} q_r ^ (m_r - m_{r+1})` along a $K$-stage descent. -/
def descentAccProd (m : Nat → Nat) (q : Nat → Rat) : Nat → Rat
  | 0 => 1
  | s + 1 => descentAccProd m q s * (q s) ^ (m s - m (s + 1))

/-- Inductive derivation system enlarging `WeightedBookDeriv` with **arbitrary $K$-stage Retained-Set
    Weighted Blue & Red Descents** (`retained_blue_descent` + `symm`), where every ray `(a, b)`
    (`1 ≤ a`, `1 ≤ b`) is covered either by cone comparison against earlier derived pairs or by a
    $K(a, b)$-stage retained-set descent schedule of arbitrary discretization `D ≥ 1`, arbitrary
    stage fractions `D = m_0 > m_1 > ... > m_K ≥ 1`, arbitrary per-stage `IsBelowKappa` parameters,
    and arbitrary earlier derived off-diagonal page bounds at every stage. -/
inductive MultiStageDescentDeriv : Rat → Rat → Prop where
  | erdos_szekeres {σ τ : Rat}
      (hσ0 : 0 < σ) (hτ0 : 0 < τ) (hsum : σ + τ ≤ 1) :
      MultiStageDescentDeriv σ τ
  | symm {σ τ : Rat}
      (h : MultiStageDescentDeriv σ τ) :
      MultiStageDescentDeriv τ σ
  | mono {σ τ σ' τ' : Rat}
      (h : MultiStageDescentDeriv σ τ)
      (hσ' : 0 < σ') (hτ' : 0 < τ')
      (hle1 : σ' ≤ σ) (hle2 : τ' ≤ τ) :
      MultiStageDescentDeriv σ' τ'
  | cone {σ1 τ1 σ2 τ2 σ τ : Rat} {a b : Nat}
      (h1 : MultiStageDescentDeriv σ1 τ1)
      (h2 : MultiStageDescentDeriv σ2 τ2)
      (hab : 1 ≤ a + b)
      (hσ0 : 0 < σ) (hτ0 : 0 < τ)
      (hσ : σ ^ (a + b) ≤ σ1 ^ a * σ2 ^ b)
      (hτ : τ ^ (a + b) ≤ τ1 ^ a * τ2 ^ b) :
      MultiStageDescentDeriv σ τ
  | retained_blue_descent {σ τ : Rat}
      (hσ0 : 0 < σ) (hσ1 : σ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
      (isChain : Nat → Nat → Bool)
      -- Branch 0 (`isChain a b = false`): cone comparison at ray `(a, b)`
      (σ1 τ1 σ2 τ2 : Nat → Nat → Rat)
      (c d : Nat → Nat → Nat)
      (hcone1 : ∀ a b, 1 ≤ a → 1 ≤ b → isChain a b = false → MultiStageDescentDeriv (σ1 a b) (τ1 a b))
      (hcone2 : ∀ a b, 1 ≤ a → 1 ≤ b → isChain a b = false → MultiStageDescentDeriv (σ2 a b) (τ2 a b))
      (hcone_ineq : ∀ a b, 1 ≤ a → 1 ≤ b → isChain a b = false →
        1 ≤ c a b + d a b ∧
        (σ ^ (c a b + d a b)) ^ a * (τ ^ (c a b + d a b)) ^ b ≤
          ((σ1 a b) ^ (c a b) * (σ2 a b) ^ (d a b)) ^ a *
          ((τ1 a b) ^ (c a b) * (τ2 a b) ^ (d a b)) ^ b)
      -- Branch 1 (`isChain a b = true`): `K(a, b)`-stage retained-set descent at ray `(a, b)`
      (D K : Nat → Nat → Nat)
      (m : Nat → Nat → Nat → Nat)
      (p_s mu_s lam_s nu_s q_s σ_p τ_p : Nat → Nat → Nat → Rat)
      (wn_s wd_s : Nat → Nat → Nat → Nat)
      (p_e mu_e lam_e nu_e σ_pe τ_pe : Nat → Nat → Rat)
      (wn_e wd_e : Nat → Nat → Nat)
      (hpage_s : ∀ a b s, 1 ≤ a → 1 ≤ b → isChain a b = true → s < K a b →
        MultiStageDescentDeriv (σ_p a b s) (τ_p a b s))
      (hpage_e : ∀ a b, 1 ≤ a → 1 ≤ b → isChain a b = true →
        MultiStageDescentDeriv (σ_pe a b) (τ_pe a b))
      (hstage : ∀ a b s, 1 ≤ a → 1 ≤ b → isChain a b = true → s < K a b →
        1 ≤ m a b (s + 1) ∧ m a b (s + 1) < m a b s ∧
        IsBelowKappa (p_s a b s) (mu_s a b s) (wn_s a b s) (wd_s a b s) (lam_s a b s) ∧
        lam_s a b s ≤ σ_p a b s ∧ 0 < nu_s a b s ∧ nu_s a b s ≤ τ_p a b s ∧
        0 < q_s a b s ∧ q_s a b s < 1 ∧ p_s a b s ≤ 1 - q_s a b s ∧
        (σ ^ (wn_s a b s + wd_s a b s)) ^ (a * D a b) *
          (τ ^ (wn_s a b s + wd_s a b s)) ^ (b * D a b) ≤
          ((lam_s a b s) ^ (wd_s a b s)) ^ (a * D a b) *
            ((descentAccProd (m a b) (q_s a b) s) ^ (wn_s a b s + wd_s a b s) *
              ((nu_s a b s) ^ (wd_s a b s) * (mu_s a b s) ^ (wn_s a b s)) ^ (m a b s)) ^ b)
      (hend : ∀ a b, 1 ≤ a → 1 ≤ b → isChain a b = true →
        1 ≤ D a b ∧ m a b 0 = D a b ∧ 1 ≤ m a b (K a b) ∧ m a b (K a b) ≤ D a b ∧
        IsBelowKappa (p_e a b) (mu_e a b) (wn_e a b) (wd_e a b) (lam_e a b) ∧
        lam_e a b ≤ σ_pe a b ∧ 0 < nu_e a b ∧ nu_e a b ≤ τ_pe a b ∧
        p_e a b ≤ 1 - τ ∧
        (σ ^ (wn_e a b + wd_e a b)) ^ (a * D a b) *
          (τ ^ (wn_e a b + wd_e a b)) ^ (b * D a b) ≤
          ((lam_e a b) ^ (wd_e a b)) ^ (a * D a b) *
            ((descentAccProd (m a b) (q_s a b) (K a b)) ^ (wn_e a b) *
              ((nu_e a b) ^ (wd_e a b) * (mu_e a b) ^ (wn_e a b)) ^ (m a b (K a b))) ^ b) :
      MultiStageDescentDeriv σ τ

/-- Every `WeightedBookDeriv` tree embeds directly into `MultiStageDescentDeriv` (as a `0`-stage descent). -/
theorem weightedBookDeriv_to_multiStage {σ τ : Rat} (h : WeightedBookDeriv σ τ) :
    MultiStageDescentDeriv σ τ := by
  induction h with
  | erdos_szekeres hσ0 hτ0 hsum =>
    exact MultiStageDescentDeriv.erdos_szekeres hσ0 hτ0 hsum
  | symm _ ih =>
    exact MultiStageDescentDeriv.symm ih
  | mono _ hσ' hτ' hle1 hle2 ih =>
    exact MultiStageDescentDeriv.mono ih hσ' hτ' hle1 hle2
  | cone _ _ hab hσ0 hτ0 hσ hτ ih1 ih2 =>
    exact MultiStageDescentDeriv.cone ih1 ih2 hab hσ0 hτ0 hσ hτ
  | @book_lemma_4_6 σ_p τ_p p mu lam nu σ τ wn wd _ hkap hlam_p hnu0 hnu_p hσ0 hσ1 hτ0 hτ1 hp_tau hred hblue ih_p =>
    refine MultiStageDescentDeriv.retained_blue_descent hσ0 hσ1 hτ0 hτ1
      (fun _ _ => true)
      (fun _ _ => σ_p) (fun _ _ => τ_p) (fun _ _ => σ_p) (fun _ _ => τ_p)
      (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ _ _ hf => by simp at hf)
      (fun _ _ _ _ hf => by simp at hf)
      (fun _ _ _ _ hf => by simp at hf)
      (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ _ => 1)
      (fun _ _ _ => p) (fun _ _ _ => mu) (fun _ _ _ => lam) (fun _ _ _ => nu)
      (fun _ _ _ => p) (fun _ _ _ => σ_p) (fun _ _ _ => τ_p)
      (fun _ _ _ => wn) (fun _ _ _ => wd)
      (fun _ _ => p) (fun _ _ => mu) (fun _ _ => lam) (fun _ _ => nu)
      (fun _ _ => σ_p) (fun _ _ => τ_p)
      (fun _ _ => wn) (fun _ _ => wd)
      (fun _ _ _ _ _ _ hs => by omega)
      (fun _ _ _ _ _ => ih_p)
      (fun _ _ _ _ _ _ hs => by omega)
      ?_
    intro a b _ha _hb _
    have ⟨_, _, hmu0, _, hlam0, _, _, _⟩ := hkap
    refine ⟨Nat.le_refl 1, rfl, Nat.le_refl 1, Nat.le_refl 1, hkap, hlam_p, hnu0, hnu_p, hp_tau, ?_⟩
    simp only [Nat.mul_one, descentAccProd, rat_one_pow, Rat.one_mul, Rat.pow_one]
    exact rat_mul_le_mul
      (rat_pow_le_pow (rat_pow_nonneg (by grind only) _) hred a)
      (rat_pow_le_pow (rat_pow_nonneg (by grind only) _) hblue b)
      (rat_pow_nonneg (rat_pow_nonneg (by grind only) _) a)
      (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg (by grind only) _) (rat_pow_nonneg (by grind only) _)) b)

/-- Positive integer numerator/denominator representation of any rational `τ ∈ (0, 1)`. -/
private theorem rat_unit_interval_num_den {τ : Rat} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ tn td : Nat, 1 ≤ tn ∧ tn < td ∧ τ = (tn : Rat) / (td : Rat) := by
  let tn : Nat := τ.num.toNat
  let td : Nat := τ.den
  have hden_pos : 0 < td := τ.den_pos
  have htd_rat : (0 : Rat) < (td : Rat) := by exact_mod_cast hden_pos
  have hτ_eq : (τ.num : Rat) / (td : Rat) = τ := by
    dsimp only [td]; rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hnum_rat_pos : (0 : Rat) < (τ.num : Rat) := by
    have hm := rat_mul_lt_mul_right hτ0 htd_rat
    rw [← hτ_eq, rat_div_mul_cancel (by grind only)] at hm
    grind only
  have hnum_pos : 0 < τ.num := by exact_mod_cast hnum_rat_pos
  have htoNat : ((tn : Nat) : Int) = τ.num := Int.toNat_of_nonneg (by omega)
  have htn_rat : (tn : Rat) = (τ.num : Rat) := by exact_mod_cast htoNat
  have htn1 : 1 ≤ tn := by omega
  have hlt_rat : (tn : Rat) < (td : Rat) := by
    rw [htn_rat]
    have hm := rat_mul_lt_mul_right hτ1 htd_rat
    rw [← hτ_eq, rat_div_mul_cancel (by grind only)] at hm
    grind only
  have hlt_nat : tn < td := by exact_mod_cast hlt_rat
  exact ⟨tn, td, htn1, hlt_nat, by rw [htn_rat, hτ_eq]⟩

/-- Weighted AM-GM upper bound at the rational tangent ray `(a, b) = (td^2 - tn^2, tn^2)` of `τ = tn / td`:
    for ANY `x, y ≥ 0` with `x + y ≤ 1`,
    `x ^ a * y ^ b ≤ (1 - τ ^ 2) ^ a * (τ ^ 2) ^ b`. -/
private theorem tangent_ray_am_gm {tn td : Nat} (htn : 1 ≤ tn) (hlt : tn < td)
    {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    let τ := (tn : Rat) / (td : Rat)
    let a := td * td - tn * tn
    let b := tn * tn
    x ^ a * y ^ b ≤ (1 - τ * τ) ^ a * (τ * τ) ^ b := by
  intro τ a b
  have htn_sq : tn * tn < td * td := Nat.mul_lt_mul_of_pos_left hlt (by omega) |> fun h1 =>
    Nat.lt_trans h1 (Nat.mul_lt_mul_of_pos_right hlt (by omega))
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have hb1 : 1 ≤ b := Nat.mul_pos htn htn
  have hab_eq : a + b = td * td := by dsimp only [a, b]; omega
  have htd_pos : (0 : Rat) < (td : Rat) := by exact_mod_cast (by omega : 0 < td)
  have htn_pos : (0 : Rat) < (tn : Rat) := by exact_mod_cast (by omega : 0 < tn)
  have hτ0 : 0 < τ := rat_div_pos htn_pos htd_pos
  have hτ1 : τ < 1 := (rat_div_lt_iff htd_pos).mpr (by
    have hlt_r : (tn : Rat) < (td : Rat) := by exact_mod_cast hlt
    grind only)
  let u := 1 - τ * τ
  let v := τ * τ
  have hu_pos : 0 < u := by
    dsimp only [u]
    have hm := rat_mul_lt_mul_left hτ1 hτ0; grind only
  have hv_pos : 0 < v := Rat.mul_pos hτ0 hτ0
  have hu_eq : u = (a : Rat) / ((td * td : Nat) : Rat) := by
    dsimp only [u, τ]
    have hc_ab : (a : Rat) + (b : Rat) = ((td * td : Nat) : Rat) := by exact_mod_cast hab_eq
    have hc_b : (b : Rat) = (tn : Rat) * (tn : Rat) := by dsimp only [b]; exact_mod_cast rfl
    have hc_td : ((td * td : Nat) : Rat) = (td : Rat) * (td : Rat) := by exact_mod_cast rfl
    have htd_ne : (td : Rat) ≠ 0 := by grind only
    grind only
  have hv_eq : v = (b : Rat) / ((td * td : Nat) : Rat) := by
    dsimp only [v, τ, b]
    have hc_b : ((tn * tn : Nat) : Rat) = (tn : Rat) * (tn : Rat) := by exact_mod_cast rfl
    have hc_td : ((td * td : Nat) : Rat) = (td : Rat) * (td : Rat) := by exact_mod_cast rfl
    have htd_ne : (td : Rat) ≠ 0 := by grind only
    grind only
  have ham := am_gm_two_blocks (a := a) (b := b) (by omega)
    (x := x / u) (y := y / v) (rat_div_nonneg hx hu_pos) (rat_div_nonneg hy hv_pos)
  have hmean_le1 : ((a : Rat) * (x / u) + (b : Rat) * (y / v)) / ((a + b : Nat) : Rat) ≤ 1 := by
    rw [hab_eq]
    have htd2_pos : (0 : Rat) < ((td * td : Nat) : Rat) := by exact_mod_cast (by omega : 0 < td * td)
    have ha_ne : (a : Rat) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hb_ne : (b : Rat) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have h1 : (a : Rat) * (x / u) = ((td * td : Nat) : Rat) * x := by
      rw [hu_eq]
      have : ((td * td : Nat) : Rat) ≠ 0 := by grind only
      grind only
    have h2 : (b : Rat) * (y / v) = ((td * td : Nat) : Rat) * y := by
      rw [hv_eq]
      have : ((td * td : Nat) : Rat) ≠ 0 := by grind only
      grind only
    rw [h1, h2, rat_div_le_iff htd2_pos]
    have hm := rat_mul_le_mul_left hxy (by grind only : 0 ≤ ((td * td : Nat) : Rat))
    grind only
  have hmean_nn : 0 ≤ ((a : Rat) * (x / u) + (b : Rat) * (y / v)) / ((a + b : Nat) : Rat) :=
    rat_div_nonneg
      (by
        have ha_nn : (0 : Rat) ≤ (a : Rat) := by exact_mod_cast Nat.zero_le a
        have hb_nn : (0 : Rat) ≤ (b : Rat) := by exact_mod_cast Nat.zero_le b
        have := Rat.mul_nonneg ha_nn (rat_div_nonneg hx hu_pos)
        have := Rat.mul_nonneg hb_nn (rat_div_nonneg hy hv_pos)
        grind only)
      (by exact_mod_cast (by omega : 0 < a + b))
  have hp_le1 := Rat.le_trans ham (rat_pow_le_one hmean_nn hmean_le1 (a + b))
  rw [rat_div_pow x u (by grind only) a, rat_div_pow y v (by grind only) b] at hp_le1
  have hM_pos : 0 < u ^ a * v ^ b := Rat.mul_pos (rat_pow_pos hu_pos a) (rat_pow_pos hv_pos b)
  have hm := rat_mul_le_mul_right hp_le1 (by grind only : 0 ≤ u ^ a * v ^ b)
  have hlhs_c : ((x ^ a / u ^ a) * (y ^ b / v ^ b)) * (u ^ a * v ^ b) = x ^ a * y ^ b := by
    have : u ^ a ≠ 0 := by have := rat_pow_pos hu_pos a; grind only
    have : v ^ b ≠ 0 := by have := rat_pow_pos hv_pos b; grind only
    grind only
  rw [hlhs_c, Rat.one_mul] at hm
  exact hm

/-- **Miracle #1 (`miracle_one_sub_tau_le_M2`):**
    At `(a, b) = (td^2 - tn^2, tn^2)` (`τ = tn / td ∈ (0, 1)`),
    `(1 - τ) ^ (2 * a) ≤ (1 - τ ^ 2) ^ a * (τ ^ 2) ^ b`. -/
private theorem miracle_one_sub_tau_le_M2 {tn td : Nat} (htn : 1 ≤ tn) (hlt : tn < td) :
    let τ := (tn : Rat) / (td : Rat)
    let a := td * td - tn * tn
    let b := tn * tn
    (1 - τ) ^ (2 * a) ≤ (1 - τ * τ) ^ a * (τ * τ) ^ b := by
  intro τ a b
  have htn_sq : tn * tn < td * td := Nat.lt_trans
    (Nat.mul_lt_mul_of_pos_left hlt (by omega))
    (Nat.mul_lt_mul_of_pos_right hlt (by omega))
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have hb1 : 1 ≤ b := Nat.mul_pos htn htn
  have htd_pos : (0 : Rat) < (td : Rat) := by exact_mod_cast (by omega : 0 < td)
  have htn_pos : (0 : Rat) < (tn : Rat) := by exact_mod_cast (by omega : 0 < tn)
  have hτ0 : 0 < τ := rat_div_pos htn_pos htd_pos
  have hτ1 : τ < 1 := (rat_div_lt_iff htd_pos).mpr (by
    have hlt_r : (tn : Rat) < (td : Rat) := by exact_mod_cast hlt
    grind only)
  have h1pτ_pos : 0 < 1 + τ := by grind only
  have h1pτ_ne : 1 + τ ≠ 0 := by grind only
  have hτ_ne : τ ≠ 0 := by grind only
  have ham := am_gm_two_blocks (a := a) (b := 2 * b) (by omega)
    (x := (1 - τ) / (1 + τ)) (y := 1 / τ)
    (rat_div_nonneg (by grind only) h1pτ_pos)
    (rat_div_nonneg (by grind only) hτ0)
  have hmean_eq1 :
      ((a : Rat) * ((1 - τ) / (1 + τ)) + ((2 * b : Nat) : Rat) * (1 / τ)) /
        ((a + 2 * b : Nat) : Rat) = 1 := by
    have hab_eq : a + b = td * td := by dsimp only [a, b]; omega
    have hc_a : (a : Rat) = ((td * td : Nat) : Rat) - (b : Rat) := by
      have h1 : (a : Rat) + (b : Rat) = ((td * td : Nat) : Rat) := by exact_mod_cast hab_eq
      grind only
    have hc_2b : ((2 * b : Nat) : Rat) = 2 * (b : Rat) := by exact_mod_cast rfl
    have hc_den : ((a + 2 * b : Nat) : Rat) = (a : Rat) + 2 * (b : Rat) := by
      have h1 : ((a + 2 * b : Nat) : Rat) = (a : Rat) + ((2 * b : Nat) : Rat) := by exact_mod_cast rfl
      rw [h1, hc_2b]
    have hc_b : (b : Rat) = (tn : Rat) * (tn : Rat) := by dsimp only [b]; exact_mod_cast rfl
    have hc_td : ((td * td : Nat) : Rat) = (td : Rat) * (td : Rat) := by exact_mod_cast rfl
    rw [hc_2b, hc_den, hc_a, hc_b, hc_td]; dsimp only [τ]
    have hden_ne : (td : Rat) * (td : Rat) - (tn : Rat) * (tn : Rat) +
        2 * ((tn : Rat) * (tn : Rat)) ≠ 0 := by
      have := Rat.mul_pos htd_pos htd_pos
      have := Rat.mul_pos htn_pos htn_pos
      grind only
    have htd_ne : (td : Rat) ≠ 0 := by grind only
    have htn_ne : (tn : Rat) ≠ 0 := by grind only
    grind only
  rw [hmean_eq1, rat_one_pow,
      rat_div_pow (1 - τ) (1 + τ) h1pτ_ne a,
      rat_div_pow 1 τ hτ_ne (2 * b), rat_one_pow] at ham
  have hden_pos : 0 < (1 + τ) ^ a * τ ^ (2 * b) :=
    Rat.mul_pos (rat_pow_pos h1pτ_pos a) (rat_pow_pos hτ0 (2 * b))
  have hm := rat_mul_le_mul_right ham (by grind only : 0 ≤ (1 + τ) ^ a * τ ^ (2 * b))
  have hlhs_c : (((1 - τ) ^ a / (1 + τ) ^ a) * (1 / τ ^ (2 * b))) * ((1 + τ) ^ a * τ ^ (2 * b)) =
      (1 - τ) ^ a := by
    have : (1 + τ) ^ a ≠ 0 := by have := rat_pow_pos h1pτ_pos a; grind only
    have : τ ^ (2 * b) ≠ 0 := by have := rat_pow_pos hτ0 (2 * b); grind only
    grind only
  rw [hlhs_c, Rat.one_mul] at hm
  have hm_1mτ := rat_mul_le_mul_left hm (rat_pow_nonneg (by grind only : 0 ≤ 1 - τ) a)
  have hlhs_2a : (1 - τ) ^ a * (1 - τ) ^ a = (1 - τ) ^ (2 * a) := by
    rw [← rat_pow_add (1 - τ) a a, Nat.two_mul]
  have hrhs_M2 : (1 - τ) ^ a * ((1 + τ) ^ a * τ ^ (2 * b)) = (1 - τ * τ) ^ a * (τ * τ) ^ b := by
    have h1 : (1 - τ) ^ a * (1 + τ) ^ a = (1 - τ * τ) ^ a := by
      rw [← rat_mul_pow (1 - τ) (1 + τ) a]
      have hdiff : (1 - τ) * (1 + τ) = 1 - τ * τ := by grind only
      rw [hdiff]
    have h2 : τ ^ (2 * b) = (τ * τ) ^ b := by
      rw [rat_pow_mul τ 2 b]
      have hsq : τ ^ 2 = τ * τ := by simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
      rw [hsq]
    rw [← h1, ← h2]; grind only
  rw [hlhs_2a, hrhs_M2] at hm_1mτ
  exact hm_1mτ

/-- Cone closure of the quadratic circle envelope `σ^2 + τ^2 ≤ 1`:
    if `σ1^2 + τ1^2 ≤ 1`, `σ2^2 + τ2^2 ≤ 1`, `σ^(a + b) ≤ σ1^a * σ2^b`, and `τ^(a + b) ≤ τ1^a * τ2^b`,
    then `σ^2 + τ^2 ≤ 1`. -/
private theorem circle_cone_closed {a b : Nat} (hab : 1 ≤ a + b)
    {σ1 τ1 σ2 τ2 σ τ : Rat}
    (hσ0 : 0 ≤ σ) (hτ0 : 0 ≤ τ)
    (h1 : σ1 * σ1 + τ1 * τ1 ≤ 1) (h2 : σ2 * σ2 + τ2 * τ2 ≤ 1)
    (hσ : σ ^ (a + b) ≤ σ1 ^ a * σ2 ^ b)
    (hτ : τ ^ (a + b) ≤ τ1 ^ a * τ2 ^ b) :
    σ * σ + τ * τ ≤ 1 := by
  have hab_pos : (0 : Rat) < ((a + b : Nat) : Rat) := by exact_mod_cast (by omega : 0 < a + b)
  have hab_cast : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by exact_mod_cast rfl
  have hσ2 : (σ * σ) ^ (a + b) ≤ (σ1 * σ1) ^ a * (σ2 * σ2) ^ b := by
    rw [rat_mul_pow σ σ (a + b), rat_mul_pow σ1 σ1 a, rat_mul_pow σ2 σ2 b]
    have hsq := rat_mul_le_mul hσ hσ (rat_pow_nonneg hσ0 _)
      (Rat.le_trans (rat_pow_nonneg hσ0 _) hσ)
    grind only
  have hτ2 : (τ * τ) ^ (a + b) ≤ (τ1 * τ1) ^ a * (τ2 * τ2) ^ b := by
    rw [rat_mul_pow τ τ (a + b), rat_mul_pow τ1 τ1 a, rat_mul_pow τ2 τ2 b]
    have hsq := rat_mul_le_mul hτ hτ (rat_pow_nonneg hτ0 _)
      (Rat.le_trans (rat_pow_nonneg hτ0 _) hτ)
    grind only
  have hamσ := am_gm_two_blocks hab (rat_sq_nonneg σ1) (rat_sq_nonneg σ2)
  have hamτ := am_gm_two_blocks hab (rat_sq_nonneg τ1) (rat_sq_nonneg τ2)
  have ha_nn : (0 : Rat) ≤ (a : Rat) := by exact_mod_cast Nat.zero_le a
  have hb_nn : (0 : Rat) ≤ (b : Rat) := by exact_mod_cast Nat.zero_le b
  have hmσ_nn : 0 ≤ ((a : Rat) * (σ1 * σ1) + (b : Rat) * (σ2 * σ2)) / ((a + b : Nat) : Rat) :=
    rat_div_nonneg
      (by
        have := Rat.mul_nonneg ha_nn (rat_sq_nonneg σ1)
        have := Rat.mul_nonneg hb_nn (rat_sq_nonneg σ2)
        grind only)
      hab_pos
  have hmτ_nn : 0 ≤ ((a : Rat) * (τ1 * τ1) + (b : Rat) * (τ2 * τ2)) / ((a + b : Nat) : Rat) :=
    rat_div_nonneg
      (by
        have := Rat.mul_nonneg ha_nn (rat_sq_nonneg τ1)
        have := Rat.mul_nonneg hb_nn (rat_sq_nonneg τ2)
        grind only)
      hab_pos
  have hle_σ := rat_le_of_pow_le_pow (rat_sq_nonneg σ) hmσ_nn hab (Rat.le_trans hσ2 hamσ)
  have hle_τ := rat_le_of_pow_le_pow (rat_sq_nonneg τ) hmτ_nn hab (Rat.le_trans hτ2 hamτ)
  have hsum_m :
      ((a : Rat) * (σ1 * σ1) + (b : Rat) * (σ2 * σ2)) / ((a + b : Nat) : Rat) +
      ((a : Rat) * (τ1 * τ1) + (b : Rat) * (τ2 * τ2)) / ((a + b : Nat) : Rat) ≤ 1 := by
    have hcomb :
        ((a : Rat) * (σ1 * σ1) + (b : Rat) * (σ2 * σ2)) / ((a + b : Nat) : Rat) +
        ((a : Rat) * (τ1 * τ1) + (b : Rat) * (τ2 * τ2)) / ((a + b : Nat) : Rat) =
        ((a : Rat) * (σ1 * σ1 + τ1 * τ1) + (b : Rat) * (σ2 * σ2 + τ2 * τ2)) / ((a + b : Nat) : Rat) := by
      have : ((a + b : Nat) : Rat) ≠ 0 := by grind only
      grind only
    rw [hcomb, rat_div_le_iff hab_pos, hab_cast]
    have hm1 := rat_mul_le_mul_left h1 ha_nn
    have hm2 := rat_mul_le_mul_left h2 hb_nn
    grind only
  grind only

private theorem refute_cone_ray_circle
    {σ τ M2 s1 t1 s2 t2 : Rat} {a b c0 d0 : Nat}
    (hσ0 : 0 < σ) (hτ0 : 0 < τ) (hM2_pos : 0 < M2)
    (hM2_lt_st : M2 < (σ * σ) ^ a * (τ * τ) ^ b)
    (h1_le : (s1 * s1) ^ a * (t1 * t1) ^ b ≤ M2)
    (h2_le : (s2 * s2) ^ a * (t2 * t2) ^ b ≤ M2)
    (hcd : 1 ≤ c0 + d0)
    (hray : (σ ^ (c0 + d0)) ^ a * (τ ^ (c0 + d0)) ^ b ≤
      (s1 ^ c0 * s2 ^ d0) ^ a * (t1 ^ c0 * t2 ^ d0) ^ b) : False := by
  let cd := c0 + d0
  have hM2_nn : 0 ≤ M2 := sb_le_of_lt hM2_pos
  have hσ_nn : 0 ≤ σ := sb_le_of_lt hσ0
  have hτ_nn : 0 ≤ τ := sb_le_of_lt hτ0
  have hray_sq : ((σ * σ) ^ a * (τ * τ) ^ b) ^ cd ≤ M2 ^ cd := by
    have hnn_lhs : 0 ≤ (σ ^ cd) ^ a * (τ ^ cd) ^ b :=
      Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg hσ_nn cd) a)
        (rat_pow_nonneg (rat_pow_nonneg hτ_nn cd) b)
    have hsq := rat_mul_le_mul hray hray hnn_lhs (Rat.le_trans hnn_lhs hray)
    have hlhs_eq : ((σ ^ cd) ^ a * (τ ^ cd) ^ b) * ((σ ^ cd) ^ a * (τ ^ cd) ^ b) =
        ((σ * σ) ^ a * (τ * τ) ^ b) ^ cd := by
      rw [rat_mul_pow ((σ * σ) ^ a) ((τ * τ) ^ b) cd,
          ← rat_pow_mul (σ * σ) a cd, Nat.mul_comm a cd, rat_pow_mul (σ * σ) cd a,
          ← rat_pow_mul (τ * τ) b cd, Nat.mul_comm b cd, rat_pow_mul (τ * τ) cd b,
          rat_mul_pow σ σ cd, rat_mul_pow τ τ cd,
          rat_mul_pow (σ ^ cd) (σ ^ cd) a, rat_mul_pow (τ ^ cd) (τ ^ cd) b]
      grind only
    have hrhs_eq :
        ((s1 ^ c0 * s2 ^ d0) ^ a * (t1 ^ c0 * t2 ^ d0) ^ b) *
        ((s1 ^ c0 * s2 ^ d0) ^ a * (t1 ^ c0 * t2 ^ d0) ^ b) =
        (((s1 * s1) ^ a * (t1 * t1) ^ b) ^ c0) *
        (((s2 * s2) ^ a * (t2 * t2) ^ b) ^ d0) := by
      rw [rat_mul_pow (s1 ^ c0) (s2 ^ d0) a,
          rat_mul_pow (t1 ^ c0) (t2 ^ d0) b,
          rat_mul_pow ((s1 * s1) ^ a) ((t1 * t1) ^ b) c0,
          rat_mul_pow ((s2 * s2) ^ a) ((t2 * t2) ^ b) d0,
          ← rat_pow_mul (s1 * s1) a c0, Nat.mul_comm a c0, rat_pow_mul (s1 * s1) c0 a,
          ← rat_pow_mul (t1 * t1) b c0, Nat.mul_comm b c0, rat_pow_mul (t1 * t1) c0 b,
          ← rat_pow_mul (s2 * s2) a d0, Nat.mul_comm a d0, rat_pow_mul (s2 * s2) d0 a,
          ← rat_pow_mul (t2 * t2) b d0, Nat.mul_comm b d0, rat_pow_mul (t2 * t2) d0 b,
          rat_mul_pow s1 s1 c0, rat_mul_pow t1 t1 c0,
          rat_mul_pow s2 s2 d0, rat_mul_pow t2 t2 d0,
          rat_mul_pow (s1 ^ c0) (s1 ^ c0) a,
          rat_mul_pow (t1 ^ c0) (t1 ^ c0) b,
          rat_mul_pow (s2 ^ d0) (s2 ^ d0) a,
          rat_mul_pow (t2 ^ d0) (t2 ^ d0) b]
      grind only
    rw [hlhs_eq, hrhs_eq] at hsq
    have hp1 := rat_pow_le_pow
      (Rat.mul_nonneg (rat_pow_nonneg (rat_sq_nonneg _) a) (rat_pow_nonneg (rat_sq_nonneg _) b))
      h1_le c0
    have hp2 := rat_pow_le_pow
      (Rat.mul_nonneg (rat_pow_nonneg (rat_sq_nonneg _) a) (rat_pow_nonneg (rat_sq_nonneg _) b))
      h2_le d0
    have hm_M2 := rat_mul_le_mul hp1 hp2
      (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg (rat_sq_nonneg _) a) (rat_pow_nonneg (rat_sq_nonneg _) b)) _)
      (rat_pow_nonneg hM2_nn _)
    dsimp only [cd]; rw [← rat_pow_add M2 c0 d0] at hm_M2
    exact Rat.le_trans hsq hm_M2
  have hgt_pow := rat_pow_lt_pow hM2_nn hM2_lt_st hcd
  grind only

private theorem refute_descent_chain_circle
    {σ τ M2 : Rat} {a b D0 K0 : Nat}
    {m0 : Nat → Nat} {p0 mu0 lam0 nu0 q0 : Nat → Rat} {wn0 wd0 : Nat → Nat}
    {pe mue lame nue : Rat} {wne wde : Nat}
    (hσ0 : 0 < σ) (hτ0 : 0 < τ) (hM2_pos : 0 < M2) (hM2_lt1 : M2 < 1)
    (hM2_lt_st : M2 < (σ * σ) ^ a * (τ * τ) ^ b)
    (hMir1 : (1 - τ) ^ (2 * a) ≤ M2)
    (hMir2 : ∀ x : Rat, 0 ≤ x → x ≤ 1 → (1 - x) ^ (2 * a) * x ^ (2 * b) ≤ M2 * M2)
    (hD1 : 1 ≤ D0) (hm0_eq : m0 0 = D0) (hmK_1 : 1 ≤ m0 K0) (hmK_le : m0 K0 ≤ D0)
    (hstage : ∀ s : Nat, s < K0 →
      1 ≤ m0 (s + 1) ∧ m0 (s + 1) < m0 s ∧
      IsBelowKappa (p0 s) (mu0 s) (wn0 s) (wd0 s) (lam0 s) ∧
      0 < nu0 s ∧ nu0 s ≤ 1 ∧
      0 < q0 s ∧ q0 s < 1 ∧ p0 s ≤ 1 - q0 s ∧
      (σ ^ (wn0 s + wd0 s)) ^ (a * D0) * (τ ^ (wn0 s + wd0 s)) ^ (b * D0) ≤
        ((lam0 s) ^ (wd0 s)) ^ (a * D0) *
          ((descentAccProd m0 q0 s) ^ (wn0 s + wd0 s) *
            ((nu0 s) ^ (wd0 s) * (mu0 s) ^ (wn0 s)) ^ (m0 s)) ^ b)
    (hkap_e : IsBelowKappa pe mue wne wde lame)
    (hnu_e0 : 0 < nue) (hnu_e1 : nue ≤ 1) (hp_e_tau : pe ≤ 1 - τ)
    (hend_ineq : (σ ^ (wne + wde)) ^ (a * D0) * (τ ^ (wne + wde)) ^ (b * D0) ≤
      (lame ^ wde) ^ (a * D0) *
        ((descentAccProd m0 q0 K0) ^ wne * (nue ^ wde * mue ^ wne) ^ (m0 K0)) ^ b) : False := by
  have hM2_nn : 0 ≤ M2 := sb_le_of_lt hM2_pos
  have hM2_le1 : M2 ≤ 1 := sb_le_of_lt hM2_lt1
  have hσ_nn : 0 ≤ σ := sb_le_of_lt hσ0
  have hτ_nn : 0 ≤ τ := sb_le_of_lt hτ0
  have hinv : ∀ s : Nat, s ≤ K0 →
      1 ≤ m0 s ∧ m0 s ≤ D0 ∧
      0 < descentAccProd m0 q0 s ∧
      (descentAccProd m0 q0 s) ^ (2 * b) ≤ M2 ^ (D0 - m0 s) := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [hm0_eq, Nat.sub_self D0, Rat.pow_zero]
      refine ⟨hD1, Nat.le_refl D0, ?_, ?_⟩
      · simp [descentAccProd]; grind only
      · simp [descentAccProd, rat_one_pow]
    | succ s ih =>
      intro hs1_le
      have hs_lt : s < K0 := by omega
      obtain ⟨_hms_1, hms_D, hQs_pos, hQs_inv⟩ := ih (by omega)
      obtain ⟨hms1_1, hms1_lt, hkap_s, hnus_0, hnus_le1, hqs_0, hqs_1, hps_q, hstart_s⟩ :=
        hstage s hs_lt
      obtain ⟨hps_0, _, hmus_0, hmus_1, hlams_0, hwns_1, hwds_1⟩ := isBelowKappa_params hkap_s
      have hkap0_s := isBelowKappa_lt_zero_eta hkap_s
      clear hkap_s
      have hQs_nn : 0 ≤ descentAccProd m0 q0 s := sb_le_of_lt hQs_pos
      have hqs_pow_le : (q0 s) ^ (2 * b) ≤ M2 := by
        clear hkap_e hstage
        exact Classical.byContradiction fun hq_gt => by
          have hM2_lt_q : M2 < (q0 s) ^ (2 * b) := by grind only
          have hmir_q := hMir2 (q0 s) (sb_le_of_lt hqs_0) (sb_le_of_lt hqs_1)
          have h1mq_lt : (1 - q0 s) ^ (2 * a) < M2 := by
            have hm := rat_mul_lt_mul_left hM2_lt_q
              (rat_pow_pos (by grind only : 0 < 1 - q0 s) (2 * a))
            have hle := sb_lt_of_lt_of_le hm hmir_q
            exact rat_lt_of_mul_lt_mul_left hM2_nn (by grind only)
          have hps_2a_lt : (p0 s) ^ (2 * a) < M2 :=
            sb_lt_of_le_of_lt (rat_pow_le_pow (sb_le_of_lt hps_0) hps_q (2 * a)) h1mq_lt
          let ws := wn0 s + wd0 s
          let Qs := descentAccProd m0 q0 s
          have hlhs_nn : 0 ≤ (σ ^ ws) ^ (a * D0) * (τ ^ ws) ^ (b * D0) :=
            Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg hσ_nn ws) _)
              (rat_pow_nonneg (rat_pow_nonneg hτ_nn ws) _)
          have hsq_s := rat_mul_le_mul hstart_s hstart_s hlhs_nn (Rat.le_trans hlhs_nn hstart_s)
          have hlhs_sq :
              ((σ ^ ws) ^ (a * D0) * (τ ^ ws) ^ (b * D0)) *
              ((σ ^ ws) ^ (a * D0) * (τ ^ ws) ^ (b * D0)) =
              ((σ * σ) ^ a * (τ * τ) ^ b) ^ (D0 * ws) := by
            rw [rat_mul_pow ((σ * σ) ^ a) ((τ * τ) ^ b) (D0 * ws),
                ← rat_pow_mul (σ * σ) a (D0 * ws),
                ← rat_pow_mul (τ * τ) b (D0 * ws),
                ← rat_pow_mul σ ws (a * D0),
                ← rat_pow_mul τ ws (b * D0),
                rat_mul_pow σ σ (a * (D0 * ws)),
                rat_mul_pow τ τ (b * (D0 * ws))]
            have he1 : ws * (a * D0) = a * (D0 * ws) := by ac_rfl
            have he2 : ws * (b * D0) = b * (D0 * ws) := by ac_rfl
            rw [he1, he2]; grind only
          rw [hlhs_sq] at hsq_s
          have hlhs_gt_M2 : M2 ^ (D0 * ws) < ((σ * σ) ^ a * (τ * τ) ^ b) ^ (D0 * ws) :=
            rat_pow_lt_pow hM2_nn hM2_lt_st (Nat.mul_pos hD1 (by omega))
          have hlam_le_s : (lam0 s) ^ (wd0 s) ≤ (1 - mu0 s) ^ (wn0 s) * (p0 s) ^ (wd0 s) :=
            sb_le_of_lt hkap0_s
          have hnu_le1_pow : ((nu0 s) ^ (wd0 s)) ^ (m0 s) ≤ 1 :=
            rat_pow_le_one (rat_pow_nonneg (sb_le_of_lt hnus_0) _)
              (rat_pow_le_one (sb_le_of_lt hnus_0) hnus_le1 _) (m0 s)
          have hrhs_base_le :
              ((lam0 s) ^ (wd0 s)) ^ (a * D0) *
                (Qs ^ ws * ((nu0 s) ^ (wd0 s) * (mu0 s) ^ (wn0 s)) ^ (m0 s)) ^ b ≤
              ((1 - mu0 s) ^ (wn0 s) * (p0 s) ^ (wd0 s)) ^ (a * D0) *
                (Qs ^ ws * ((mu0 s) ^ (wn0 s)) ^ (m0 s)) ^ b := by
            have h1 := rat_pow_le_pow (rat_pow_nonneg (sb_le_of_lt hlams_0) (wd0 s)) hlam_le_s (a * D0)
            rw [rat_mul_pow ((nu0 s) ^ (wd0 s)) ((mu0 s) ^ (wn0 s)) (m0 s)]
            have h2 := rat_mul_le_mul_right hnu_le1_pow
              (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hmus_0) (wn0 s)) (m0 s))
            rw [Rat.one_mul] at h2
            have h3 := rat_pow_le_pow
              (Rat.mul_nonneg (rat_pow_nonneg hQs_nn ws)
                (Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hnus_0) (wd0 s)) (m0 s))
                  (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hmus_0) (wn0 s)) (m0 s))))
              (rat_mul_le_mul_left h2 (rat_pow_nonneg hQs_nn ws)) b
            exact rat_mul_le_mul h1 h3
              (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hlams_0) (wd0 s)) (a * D0))
              (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg hQs_nn ws)
                (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hmus_0) (wn0 s)) (m0 s))) b)
          have hrhs_nn : 0 ≤ ((lam0 s) ^ (wd0 s)) ^ (a * D0) *
              (Qs ^ ws * ((nu0 s) ^ (wd0 s) * (mu0 s) ^ (wn0 s)) ^ (m0 s)) ^ b :=
            Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hlams_0) _) _)
              (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg hQs_nn _)
                (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg (sb_le_of_lt hnus_0) _) (rat_pow_nonneg (sb_le_of_lt hmus_0) _)) _)) _)
          have hrhs_sq_le := rat_mul_le_mul hrhs_base_le hrhs_base_le hrhs_nn (Rat.le_trans hrhs_nn hrhs_base_le)
          have hrhs_split :
              (((1 - mu0 s) ^ (wn0 s) * (p0 s) ^ (wd0 s)) ^ (a * D0) *
                (Qs ^ ws * ((mu0 s) ^ (wn0 s)) ^ (m0 s)) ^ b) *
              (((1 - mu0 s) ^ (wn0 s) * (p0 s) ^ (wd0 s)) ^ (a * D0) *
                (Qs ^ ws * ((mu0 s) ^ (wn0 s)) ^ (m0 s)) ^ b) =
              (Qs ^ (2 * b) * (1 - mu0 s) ^ (2 * a * D0) * (mu0 s) ^ (2 * b * m0 s)) ^ (wn0 s) *
              (Qs ^ (2 * b) * (p0 s) ^ (2 * a * D0)) ^ (wd0 s) := by
            dsimp only [ws]
            rw [rat_mul_pow ((1 - mu0 s) ^ (wn0 s)) ((p0 s) ^ (wd0 s)) (a * D0),
                rat_mul_pow (Qs ^ (wn0 s + wd0 s)) (((mu0 s) ^ (wn0 s)) ^ (m0 s)) b,
                rat_pow_add Qs (wn0 s) (wd0 s),
                rat_mul_pow (Qs ^ (wn0 s)) (Qs ^ (wd0 s)) b,
                rat_mul_pow (Qs ^ (2 * b) * (1 - mu0 s) ^ (2 * a * D0)) ((mu0 s) ^ (2 * b * m0 s)) (wn0 s),
                rat_mul_pow (Qs ^ (2 * b)) ((1 - mu0 s) ^ (2 * a * D0)) (wn0 s),
                rat_mul_pow (Qs ^ (2 * b)) ((p0 s) ^ (2 * a * D0)) (wd0 s),
                ← rat_pow_mul (1 - mu0 s) (wn0 s) (a * D0),
                ← rat_pow_mul (p0 s) (wd0 s) (a * D0),
                ← rat_pow_mul (mu0 s) (wn0 s) (m0 s),
                ← rat_pow_mul (mu0 s) (wn0 s * m0 s) b,
                ← rat_pow_mul Qs (wn0 s) b,
                ← rat_pow_mul Qs (wd0 s) b,
                ← rat_pow_mul Qs (2 * b) (wn0 s),
                ← rat_pow_mul Qs (2 * b) (wd0 s),
                ← rat_pow_mul (1 - mu0 s) (2 * a * D0) (wn0 s),
                ← rat_pow_mul (mu0 s) (2 * b * m0 s) (wn0 s),
                ← rat_pow_mul (p0 s) (2 * a * D0) (wd0 s)]
            have h2aD : 2 * a * D0 * wn0 s = (wn0 s * (a * D0)) + (wn0 s * (a * D0)) := by
              rw [← Nat.two_mul]; ac_rfl
            have h2aDw : 2 * a * D0 * wd0 s = (wd0 s * (a * D0)) + (wd0 s * (a * D0)) := by
              rw [← Nat.two_mul]; ac_rfl
            have h2bm : 2 * b * m0 s * wn0 s = (wn0 s * m0 s * b) + (wn0 s * m0 s * b) := by
              rw [← Nat.two_mul]; ac_rfl
            have h2b1 : 2 * b * wn0 s = (wn0 s * b) + (wn0 s * b) := by
              rw [← Nat.two_mul]; ac_rfl
            have h2b2 : 2 * b * wd0 s = (wd0 s * b) + (wd0 s * b) := by
              rw [← Nat.two_mul]; ac_rfl
            rw [h2aD, h2aDw, h2bm, h2b1, h2b2,
                rat_pow_add, rat_pow_add, rat_pow_add, rat_pow_add, rat_pow_add]
            grind only
          rw [hrhs_split] at hrhs_sq_le
          have h1mmus_nn : 0 ≤ 1 - mu0 s := by grind only
          have h1mmus_le1 : 1 - mu0 s ≤ 1 := by grind only
          have hwn_base_s :
              Qs ^ (2 * b) * (1 - mu0 s) ^ (2 * a * D0) * (mu0 s) ^ (2 * b * m0 s) ≤ M2 ^ D0 := by
            have hanti_1m : (1 - mu0 s) ^ (2 * a * D0) ≤ (1 - mu0 s) ^ (2 * a * m0 s) :=
              rat_pow_anti_exp h1mmus_nn h1mmus_le1 (Nat.mul_le_mul_left (2 * a) hms_D)
            have hm1 := rat_mul_le_mul_right
              (rat_mul_le_mul hQs_inv hanti_1m (rat_pow_nonneg hQs_nn (2 * b)) (rat_pow_nonneg h1mmus_nn (2 * a * m0 s)))
              (rat_pow_nonneg (sb_le_of_lt hmus_0) (2 * b * m0 s))
            have hpair_mu : (1 - mu0 s) ^ (2 * a * m0 s) * (mu0 s) ^ (2 * b * m0 s) ≤ M2 ^ (m0 s) := by
              rw [rat_pow_mul (1 - mu0 s) (2 * a) (m0 s),
                  rat_pow_mul (mu0 s) (2 * b) (m0 s),
                  ← rat_mul_pow ((1 - mu0 s) ^ (2 * a)) ((mu0 s) ^ (2 * b)) (m0 s)]
              have hmir_mu := hMir2 (mu0 s) (sb_le_of_lt hmus_0) (sb_le_of_lt hmus_1)
              have hM2_sq_le : M2 * M2 ≤ M2 := by
                have hm := rat_mul_le_mul_left hM2_le1 hM2_nn
                grind only
              exact rat_pow_le_pow
                (Rat.mul_nonneg (rat_pow_nonneg h1mmus_nn _) (rat_pow_nonneg (sb_le_of_lt hmus_0) _))
                (Rat.le_trans hmir_mu hM2_sq_le) (m0 s)
            have hm2 := rat_mul_le_mul_left hpair_mu (rat_pow_nonneg hM2_nn (D0 - m0 s))
            rw [← rat_pow_add M2 (D0 - m0 s) (m0 s), show (D0 - m0 s) + m0 s = D0 by omega] at hm2
            have hassoc : M2 ^ (D0 - m0 s) * (1 - mu0 s) ^ (2 * a * m0 s) * (mu0 s) ^ (2 * b * m0 s) =
                M2 ^ (D0 - m0 s) * ((1 - mu0 s) ^ (2 * a * m0 s) * (mu0 s) ^ (2 * b * m0 s)) := by grind only
            rw [hassoc] at hm1
            exact Rat.le_trans hm1 hm2
          have hwd_base_s : Qs ^ (2 * b) * (p0 s) ^ (2 * a * D0) < M2 ^ D0 := by
            have hQs_le1 : Qs ^ (2 * b) ≤ 1 :=
              Rat.le_trans hQs_inv (rat_pow_le_one hM2_nn hM2_le1 (D0 - m0 s))
            rw [rat_pow_mul (p0 s) (2 * a) D0]
            have hp_strict := rat_pow_lt_pow (rat_pow_nonneg (sb_le_of_lt hps_0) (2 * a)) hps_2a_lt hD1
            have hm1 := rat_mul_le_mul_right hQs_le1
              (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hps_0) (2 * a)) D0)
            rw [Rat.one_mul] at hm1
            exact sb_lt_of_le_of_lt hm1 hp_strict
          have hp_wn_s := rat_pow_le_pow
            (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg hQs_nn (2 * b)) (rat_pow_nonneg h1mmus_nn (2 * a * D0)))
              (rat_pow_nonneg (sb_le_of_lt hmus_0) (2 * b * m0 s)))
            hwn_base_s (wn0 s)
          have hp_wd_s := rat_pow_lt_pow
            (Rat.mul_nonneg (rat_pow_nonneg hQs_nn (2 * b)) (rat_pow_nonneg (sb_le_of_lt hps_0) (2 * a * D0)))
            hwd_base_s hwds_1
          have hM2D_pos : 0 < (M2 ^ D0) ^ (wn0 s) := rat_pow_pos (rat_pow_pos hM2_pos D0) (wn0 s)
          have hm_a := rat_mul_le_mul_right hp_wn_s
            (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg hQs_nn (2 * b)) (rat_pow_nonneg (sb_le_of_lt hps_0) (2 * a * D0))) (wd0 s))
          have hm_b := rat_mul_lt_mul_left hp_wd_s hM2D_pos
          have hrhs_lt_M2 :
              (Qs ^ (2 * b) * (1 - mu0 s) ^ (2 * a * D0) * (mu0 s) ^ (2 * b * m0 s)) ^ (wn0 s) *
              (Qs ^ (2 * b) * (p0 s) ^ (2 * a * D0)) ^ (wd0 s) <
              M2 ^ (D0 * ws) := by
            have hlt := sb_lt_of_le_of_lt hm_a hm_b
            rw [← rat_pow_add (M2 ^ D0) (wn0 s) (wd0 s),
                ← rat_pow_mul M2 D0 (wn0 s + wd0 s)] at hlt
            exact hlt
          have hcontr := sb_lt_of_le_of_lt hsq_s (sb_lt_of_le_of_lt hrhs_sq_le hrhs_lt_M2)
          exact sb_lt_irrefl (sb_lt_trans hlhs_gt_M2 hcontr)
      refine ⟨hms1_1, by omega, ?_, ?_⟩
      · simp only [descentAccProd]
        exact Rat.mul_pos hQs_pos (rat_pow_pos hqs_0 _)
      · simp only [descentAccProd]
        rw [rat_mul_pow, ← rat_pow_mul (q0 s) (m0 s - m0 (s + 1)) (2 * b),
            Nat.mul_comm (m0 s - m0 (s + 1)) (2 * b),
            rat_pow_mul (q0 s) (2 * b) (m0 s - m0 (s + 1))]
        have hp_q := rat_pow_le_pow (rat_pow_nonneg (sb_le_of_lt hqs_0) (2 * b)) hqs_pow_le (m0 s - m0 (s + 1))
        have hm := rat_mul_le_mul hQs_inv hp_q
          (rat_pow_nonneg hQs_nn (2 * b))
          (rat_pow_nonneg hM2_nn _)
        rw [← rat_pow_add M2 (D0 - m0 s) (m0 s - m0 (s + 1)),
            show (D0 - m0 s) + (m0 s - m0 (s + 1)) = D0 - m0 (s + 1) by omega] at hm
        exact hm
  obtain ⟨_, _, hQK_pos, hQK_inv⟩ := hinv K0 (Nat.le_refl K0)
  have hQK_nn : 0 ≤ descentAccProd m0 q0 K0 := sb_le_of_lt hQK_pos
  obtain ⟨hpe_0, _, hmue_0, hmue_1, hlame_0, hwne_1, _hwde_1⟩ := isBelowKappa_params hkap_e
  have hkap0_e := isBelowKappa_lt_zero_eta hkap_e
  clear hkap_e hstage hinv
  let we := wne + wde
  let QK := descentAccProd m0 q0 K0
  have hlhs_nn : 0 ≤ (σ ^ we) ^ (a * D0) * (τ ^ we) ^ (b * D0) :=
    Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg hσ_nn we) _)
      (rat_pow_nonneg (rat_pow_nonneg hτ_nn we) _)
  have hsq_e := rat_mul_le_mul hend_ineq hend_ineq hlhs_nn (Rat.le_trans hlhs_nn hend_ineq)
  have hlhs_sq :
      ((σ ^ we) ^ (a * D0) * (τ ^ we) ^ (b * D0)) *
      ((σ ^ we) ^ (a * D0) * (τ ^ we) ^ (b * D0)) =
      ((σ * σ) ^ a * (τ * τ) ^ b) ^ (D0 * we) := by
    rw [rat_mul_pow ((σ * σ) ^ a) ((τ * τ) ^ b) (D0 * we),
        ← rat_pow_mul (σ * σ) a (D0 * we),
        ← rat_pow_mul (τ * τ) b (D0 * we),
        ← rat_pow_mul σ we (a * D0),
        ← rat_pow_mul τ we (b * D0),
        rat_mul_pow σ σ (a * (D0 * we)),
        rat_mul_pow τ τ (b * (D0 * we))]
    have he1 : we * (a * D0) = a * (D0 * we) := by ac_rfl
    have he2 : we * (b * D0) = b * (D0 * we) := by ac_rfl
    rw [he1, he2]; grind only
  rw [hlhs_sq] at hsq_e
  have hlhs_gt_M2 : M2 ^ (D0 * we) < ((σ * σ) ^ a * (τ * τ) ^ b) ^ (D0 * we) :=
    rat_pow_lt_pow hM2_nn hM2_lt_st (Nat.mul_pos hD1 (by omega))
  have hlam_le_e : lame ^ wde ≤ (1 - mue) ^ wne * pe ^ wde := sb_le_of_lt hkap0_e
  have hnu_le1_pow : (nue ^ wde) ^ (m0 K0) ≤ 1 :=
    rat_pow_le_one (rat_pow_nonneg (sb_le_of_lt hnu_e0) _)
      (rat_pow_le_one (sb_le_of_lt hnu_e0) hnu_e1 _) (m0 K0)
  have hrhs_base_le :
      (lame ^ wde) ^ (a * D0) * (QK ^ wne * (nue ^ wde * mue ^ wne) ^ (m0 K0)) ^ b ≤
      ((1 - mue) ^ wne * pe ^ wde) ^ (a * D0) * (QK ^ wne * (mue ^ wne) ^ (m0 K0)) ^ b := by
    have h1 := rat_pow_le_pow (rat_pow_nonneg (sb_le_of_lt hlame_0) wde) hlam_le_e (a * D0)
    rw [rat_mul_pow (nue ^ wde) (mue ^ wne) (m0 K0)]
    have h2 := rat_mul_le_mul_right hnu_le1_pow
      (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hmue_0) wne) (m0 K0))
    rw [Rat.one_mul] at h2
    have h3 := rat_pow_le_pow
      (Rat.mul_nonneg (rat_pow_nonneg hQK_nn wne)
        (Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hnu_e0) wde) (m0 K0))
          (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hmue_0) wne) (m0 K0))))
      (rat_mul_le_mul_left h2 (rat_pow_nonneg hQK_nn wne)) b
    exact rat_mul_le_mul h1 h3
      (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hlame_0) wde) (a * D0))
      (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg hQK_nn wne)
        (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hmue_0) wne) (m0 K0))) b)
  have hrhs_nn : 0 ≤ (lame ^ wde) ^ (a * D0) * (QK ^ wne * (nue ^ wde * mue ^ wne) ^ (m0 K0)) ^ b :=
    Rat.mul_nonneg (rat_pow_nonneg (rat_pow_nonneg (sb_le_of_lt hlame_0) _) _)
      (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg hQK_nn _)
        (rat_pow_nonneg (Rat.mul_nonneg (rat_pow_nonneg (sb_le_of_lt hnu_e0) _) (rat_pow_nonneg (sb_le_of_lt hmue_0) _)) _)) _)
  have hrhs_sq_le := rat_mul_le_mul hrhs_base_le hrhs_base_le hrhs_nn (Rat.le_trans hrhs_nn hrhs_base_le)
  have hrhs_split :
      (((1 - mue) ^ wne * pe ^ wde) ^ (a * D0) * (QK ^ wne * (mue ^ wne) ^ (m0 K0)) ^ b) *
      (((1 - mue) ^ wne * pe ^ wde) ^ (a * D0) * (QK ^ wne * (mue ^ wne) ^ (m0 K0)) ^ b) =
      (QK ^ (2 * b) * (1 - mue) ^ (2 * a * D0) * mue ^ (2 * b * m0 K0)) ^ wne *
      (pe ^ (2 * a * D0)) ^ wde := by
    rw [rat_mul_pow ((1 - mue) ^ wne) (pe ^ wde) (a * D0),
        rat_mul_pow (QK ^ wne) ((mue ^ wne) ^ (m0 K0)) b,
        rat_mul_pow (QK ^ (2 * b) * (1 - mue) ^ (2 * a * D0)) (mue ^ (2 * b * m0 K0)) wne,
        rat_mul_pow (QK ^ (2 * b)) ((1 - mue) ^ (2 * a * D0)) wne,
        ← rat_pow_mul (1 - mue) wne (a * D0),
        ← rat_pow_mul pe wde (a * D0),
        ← rat_pow_mul mue wne (m0 K0),
        ← rat_pow_mul mue (wne * m0 K0) b,
        ← rat_pow_mul QK wne b,
        ← rat_pow_mul QK (2 * b) wne,
        ← rat_pow_mul (1 - mue) (2 * a * D0) wne,
        ← rat_pow_mul mue (2 * b * m0 K0) wne,
        ← rat_pow_mul pe (2 * a * D0) wde]
    have h2aD : 2 * a * D0 * wne = (wne * (a * D0)) + (wne * (a * D0)) := by
      rw [← Nat.two_mul]; ac_rfl
    have h2aDw : 2 * a * D0 * wde = (wde * (a * D0)) + (wde * (a * D0)) := by
      rw [← Nat.two_mul]; ac_rfl
    have h2bm : 2 * b * m0 K0 * wne = (wne * m0 K0 * b) + (wne * m0 K0 * b) := by
      rw [← Nat.two_mul]; ac_rfl
    have h2b1 : 2 * b * wne = (wne * b) + (wne * b) := by
      rw [← Nat.two_mul]; ac_rfl
    rw [h2aD, h2aDw, h2bm, h2b1, rat_pow_add, rat_pow_add, rat_pow_add, rat_pow_add]
    grind only
  rw [hrhs_split] at hrhs_sq_le
  have h1mmue_nn : 0 ≤ 1 - mue := by grind only
  have h1mmue_le1 : 1 - mue ≤ 1 := by grind only
  have hwn_base_e :
      QK ^ (2 * b) * (1 - mue) ^ (2 * a * D0) * mue ^ (2 * b * m0 K0) < M2 ^ D0 := by
    have hanti_1m : (1 - mue) ^ (2 * a * D0) ≤ (1 - mue) ^ (2 * a * m0 K0) :=
      rat_pow_anti_exp h1mmue_nn h1mmue_le1 (Nat.mul_le_mul_left (2 * a) hmK_le)
    have hm1 := rat_mul_le_mul_right
      (rat_mul_le_mul hQK_inv hanti_1m (rat_pow_nonneg hQK_nn (2 * b)) (rat_pow_nonneg h1mmue_nn (2 * a * m0 K0)))
      (rat_pow_nonneg (sb_le_of_lt hmue_0) (2 * b * m0 K0))
    have hpair_mu_lt : (1 - mue) ^ (2 * a * m0 K0) * mue ^ (2 * b * m0 K0) < M2 ^ (m0 K0) := by
      rw [rat_pow_mul (1 - mue) (2 * a) (m0 K0),
          rat_pow_mul mue (2 * b) (m0 K0),
          ← rat_mul_pow ((1 - mue) ^ (2 * a)) (mue ^ (2 * b)) (m0 K0)]
      have hmir_mu := hMir2 mue (sb_le_of_lt hmue_0) (sb_le_of_lt hmue_1)
      have hM2_sq_lt : M2 * M2 < M2 := by
        have hm := rat_mul_lt_mul_left hM2_lt1 hM2_pos
        grind only
      exact rat_pow_lt_pow
        (Rat.mul_nonneg (rat_pow_nonneg h1mmue_nn _) (rat_pow_nonneg (sb_le_of_lt hmue_0) _))
        (sb_lt_of_le_of_lt hmir_mu hM2_sq_lt) hmK_1
    have hm2 := rat_mul_lt_mul_left hpair_mu_lt (rat_pow_pos hM2_pos (D0 - m0 K0))
    rw [← rat_pow_add M2 (D0 - m0 K0) (m0 K0), show (D0 - m0 K0) + m0 K0 = D0 by omega] at hm2
    have hassoc : M2 ^ (D0 - m0 K0) * (1 - mue) ^ (2 * a * m0 K0) * mue ^ (2 * b * m0 K0) =
        M2 ^ (D0 - m0 K0) * ((1 - mue) ^ (2 * a * m0 K0) * mue ^ (2 * b * m0 K0)) := by grind only
    rw [hassoc] at hm1
    exact sb_lt_of_le_of_lt hm1 hm2
  have hwd_base_e : pe ^ (2 * a * D0) ≤ M2 ^ D0 := by
    rw [rat_pow_mul pe (2 * a) D0]
    have h1 := rat_pow_le_pow (sb_le_of_lt hpe_0) hp_e_tau (2 * a)
    exact rat_pow_le_pow (rat_pow_nonneg (sb_le_of_lt hpe_0) _) (Rat.le_trans h1 hMir1) D0
  have hp_wn_e := rat_pow_lt_pow
    (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg hQK_nn (2 * b)) (rat_pow_nonneg h1mmue_nn (2 * a * D0)))
      (rat_pow_nonneg (sb_le_of_lt hmue_0) (2 * b * m0 K0)))
    hwn_base_e hwne_1
  have hp_wd_e := rat_pow_le_pow (rat_pow_nonneg (sb_le_of_lt hpe_0) (2 * a * D0)) hwd_base_e wde
  have hM2D_pos : 0 < (M2 ^ D0) ^ wne := rat_pow_pos (rat_pow_pos hM2_pos D0) wne
  have hm_a := rat_mul_lt_mul_right hp_wn_e
    (rat_pow_pos (rat_pow_pos hpe_0 (2 * a * D0)) wde)
  have hm_b := rat_mul_le_mul_left hp_wd_e (sb_le_of_lt hM2D_pos)
  have hrhs_lt_M2 :
      (QK ^ (2 * b) * (1 - mue) ^ (2 * a * D0) * mue ^ (2 * b * m0 K0)) ^ wne *
      (pe ^ (2 * a * D0)) ^ wde <
      M2 ^ (D0 * we) := by
    have hlt := sb_lt_of_lt_of_le hm_a hm_b
    rw [← rat_pow_add (M2 ^ D0) wne wde,
        ← rat_pow_mul M2 D0 (wne + wde)] at hlt
    exact hlt
  have hcontr := sb_lt_of_le_of_lt hsq_e (sb_lt_of_le_of_lt hrhs_sq_le hrhs_lt_M2)
  exact sb_lt_irrefl (sb_lt_trans hlhs_gt_M2 hcontr)

/-- Structural invariance theorem for `MultiStageDescentDeriv`:
    every node `(σ, τ)` satisfies `0 < σ < 1`, `0 < τ < 1`, and `σ ^ 2 + τ ^ 2 ≤ 1`. -/
theorem multiStageDescentDeriv_circle {σ τ : Rat} (h : MultiStageDescentDeriv σ τ) :
    0 < σ ∧ σ < 1 ∧ 0 < τ ∧ τ < 1 ∧ σ * σ + τ * τ ≤ 1 := by
  induction h with
  | @erdos_szekeres σ τ hσ0 hτ0 hsum =>
    refine ⟨hσ0, by grind only, hτ0, by grind only, ?_⟩
    have hsq : (σ + τ) * (σ + τ) ≤ 1 * 1 := rat_mul_le_mul hsum hsum (by grind only) (by grind only)
    have h2st : 0 < 2 * (σ * τ) := by have := Rat.mul_pos hσ0 hτ0; grind only
    grind only
  | @symm σ τ _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    exact ⟨h3, h4, h1, h2, by grind only⟩
  | @mono σ τ σ' τ' _ hσ' hτ' hle1 hle2 ih =>
    obtain ⟨_, hσ1, _, hτ1, hcirc⟩ := ih
    have hs1 := rat_mul_le_mul hle1 hle1 (by grind only) (by grind only)
    have hs2 := rat_mul_le_mul hle2 hle2 (by grind only) (by grind only)
    exact ⟨hσ', sb_lt_of_le_of_lt hle1 hσ1, hτ', sb_lt_of_le_of_lt hle2 hτ1, by grind only⟩
  | @cone σ1 τ1 σ2 τ2 σ τ a b _ _ hab hσ0 hτ0 hσ hτ ih1 ih2 =>
    obtain ⟨_, _, _, _, hc1⟩ := ih1
    obtain ⟨_, _, _, _, hc2⟩ := ih2
    have hcirc := circle_cone_closed hab (by grind only) (by grind only) hc1 hc2 hσ hτ
    have hσ_lt1 : σ < 1 := by
      have hτ_sq_pos : 0 < τ * τ := Rat.mul_pos hτ0 hτ0
      have hσ_sq_lt1 : σ * σ < 1 := by grind only
      exact Classical.byContradiction fun hge1 => by
        have h1 : 1 * 1 ≤ σ * σ := rat_mul_le_mul (by grind only) (by grind only) (by grind only) (by grind only)
        grind only
    have hτ_lt1 : τ < 1 := by
      have hσ_sq_pos : 0 < σ * σ := Rat.mul_pos hσ0 hσ0
      have hτ_sq_lt1 : τ * τ < 1 := by grind only
      exact Classical.byContradiction fun hge1 => by
        have h1 : 1 * 1 ≤ τ * τ := rat_mul_le_mul (by grind only) (by grind only) (by grind only) (by grind only)
        grind only
    exact ⟨hσ0, hσ_lt1, hτ0, hτ_lt1, hcirc⟩
  | @retained_blue_descent σ τ hσ0 hσ1 hτ0 hτ1 isChain
      σ1 τ1 σ2 τ2 c d _hcone1 _hcone2 hcone_ineq
      D K m p_s mu_s lam_s nu_s q_s σ_p τ_p wn_s wd_s
      p_e mu_e lam_e nu_e σ_pe τ_pe wn_e wd_e
      _hpage_s _hpage_e hstage hend
      ih_cone1 ih_cone2 ih_page_s ih_page_e =>
    refine ⟨hσ0, hσ1, hτ0, hτ1, ?_⟩
    exact Classical.byContradiction fun hnot => by
      have hgt1 : 1 < σ * σ + τ * τ := by grind only
      obtain ⟨tn, td, htn1, hlt_nd, hτ_nd⟩ := rat_unit_interval_num_den hτ0 hτ1
      have htn_sq : tn * tn < td * td := Nat.lt_trans
        (Nat.mul_lt_mul_of_pos_left hlt_nd (by omega))
        (Nat.mul_lt_mul_of_pos_right hlt_nd (by omega))
      let a := td * td - tn * tn
      let b := tn * tn
      have ha1 : 1 ≤ a := by dsimp only [a]; omega
      have hb1 : 1 ≤ b := Nat.mul_pos htn1 htn1
      let M2 := (1 - τ * τ) ^ a * (τ * τ) ^ b
      have h1mτ2_pos : 0 < 1 - τ * τ := by
        have hm := rat_mul_lt_mul_left hτ1 hτ0; grind only
      have hτ2_pos : 0 < τ * τ := Rat.mul_pos hτ0 hτ0
      have hM2_pos : 0 < M2 := Rat.mul_pos (rat_pow_pos h1mτ2_pos a) (rat_pow_pos hτ2_pos b)
      have hM2_lt1 : M2 < 1 := by
        dsimp only [M2]
        have h1 : (1 - τ * τ) ^ a < 1 := by
          have hp := rat_pow_lt_pow (sb_le_of_lt h1mτ2_pos) (by grind only : 1 - τ * τ < 1) ha1
          rw [rat_one_pow] at hp; exact hp
        have h2 : (τ * τ) ^ b ≤ 1 := rat_pow_le_one (sb_le_of_lt hτ2_pos) (by grind only) b
        have hm := rat_mul_le_mul (Rat.le_refl (a := (1 - τ * τ) ^ a)) h2
          (rat_pow_nonneg (sb_le_of_lt h1mτ2_pos) a) (by grind only)
        grind only
      have hM2_lt_st : M2 < (σ * σ) ^ a * (τ * τ) ^ b := by
        dsimp only [M2]
        have hσ2_gt : 1 - τ * τ < σ * σ := by grind only
        exact rat_mul_lt_mul_right (rat_pow_lt_pow (sb_le_of_lt h1mτ2_pos) hσ2_gt ha1) (rat_pow_pos hτ2_pos b)
      have hMiracle1 : (1 - τ) ^ (2 * a) ≤ M2 := by
        have h := miracle_one_sub_tau_le_M2 htn1 hlt_nd
        dsimp only at h; rw [← hτ_nd] at h; exact h
      have hMiracle2 : ∀ x : Rat, 0 ≤ x → x ≤ 1 →
          (1 - x) ^ (2 * a) * x ^ (2 * b) ≤ M2 * M2 := by
        intro x hx0 hx1
        have h1 := tangent_ray_am_gm htn1 hlt_nd (x := 1 - x) (y := x) (by grind only) hx0 (by grind only)
        dsimp only at h1
        rw [← hτ_nd] at h1
        change (1 - x) ^ a * x ^ b ≤ M2 at h1
        have hnn : 0 ≤ (1 - x) ^ a * x ^ b :=
          Rat.mul_nonneg (rat_pow_nonneg (by grind only) a) (rat_pow_nonneg hx0 b)
        have hsq := rat_mul_le_mul h1 h1 hnn (sb_le_of_lt hM2_pos)
        have hlhs : ((1 - x) ^ a * x ^ b) * ((1 - x) ^ a * x ^ b) =
            (1 - x) ^ (2 * a) * x ^ (2 * b) := by
          have h2a : 2 * a = a + a := Nat.two_mul a
          have h2b : 2 * b = b + b := Nat.two_mul b
          rw [h2a, h2b, rat_pow_add (1 - x) a a, rat_pow_add x b b]
          grind only
        rw [hlhs] at hsq; exact hsq
      cases htag : isChain a b with
      | false =>
        obtain ⟨_, _, _, _, hc1⟩ := ih_cone1 a b ha1 hb1 htag
        obtain ⟨_, _, _, _, hc2⟩ := ih_cone2 a b ha1 hb1 htag
        obtain ⟨hcd, hray⟩ := hcone_ineq a b ha1 hb1 htag
        have h1_le_M2 : ((σ1 a b) * (σ1 a b)) ^ a * ((τ1 a b) * (τ1 a b)) ^ b ≤ M2 := by
          have h := tangent_ray_am_gm htn1 hlt_nd (rat_sq_nonneg (σ1 a b)) (rat_sq_nonneg (τ1 a b)) hc1
          dsimp only at h; rw [← hτ_nd] at h; exact h
        have h2_le_M2 : ((σ2 a b) * (σ2 a b)) ^ a * ((τ2 a b) * (τ2 a b)) ^ b ≤ M2 := by
          have h := tangent_ray_am_gm htn1 hlt_nd (rat_sq_nonneg (σ2 a b)) (rat_sq_nonneg (τ2 a b)) hc2
          dsimp only at h; rw [← hτ_nd] at h; exact h
        exact refute_cone_ray_circle hσ0 hτ0 hM2_pos hM2_lt_st h1_le_M2 h2_le_M2 hcd hray
      | true =>
        obtain ⟨hD1, hm0_eq, hmK_1, hmK_le, hkap_e, _hlam_pe, hnu_e0, hnu_pe, hp_e_tau, hend_ineq⟩ :=
          hend a b ha1 hb1 htag
        obtain ⟨_, _, _, hτpe_1, _⟩ := ih_page_e a b ha1 hb1 htag
        have hnue_le1 : nu_e a b ≤ 1 := by grind only
        exact refute_descent_chain_circle hσ0 hτ0 hM2_pos hM2_lt1 hM2_lt_st hMiracle1 hMiracle2
          hD1 hm0_eq hmK_1 hmK_le
          (fun s hs => by
            obtain ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, h10⟩ := hstage a b s ha1 hb1 htag hs
            obtain ⟨_, _, _, hτps_1, _⟩ := ih_page_s a b s ha1 hb1 htag hs
            exact ⟨h1, h2, h3, h5, by grind only, h7, h8, h9, h10⟩)
          hkap_e hnu_e0 hnue_le1 hp_e_tau hend_ineq

/-- **Main Open Problem 3b Resolution, Part II (`multi_stage_descent_circle_lower_barrier`, Kim–Liu line 984):**
    For **every** admissible pair `(σ, τ)` derivable by arbitrary finite trees of Erdős–Szekeres,
    symmetry, monotonicity, cone interpolation, 0-stage weighted books, AND arbitrary $K$-stage
    Retained-Set Weighted Blue & Red Descents with iterated off-diagonal page bounds from earlier
    descents (`MultiStageDescentDeriv σ τ`):
    1. `σ ^ 2 + τ ^ 2 ≤ 1`,
    2. Any diagonal pair base `B_pair > 0` with `1 ≤ B_pair * σ * τ` satisfies `(2 : Rat) ≤ B_pair`,
    3. Any final diagonal Corollary 4.3 step at `p = 1 / 2` (`IsBelowKappa (1/2) mu wn wd lam`,
       `lam ≤ σ`, `0 < nu ≤ τ`, `1 ≤ B ^ (wn + wd) * (lam ^ wd * (nu ^ wd * mu ^ wn))`, `0 < B`)
       satisfies `(23 : Rat) / 10 < B` ($B > 2.30$). -/
theorem multi_stage_descent_circle_lower_barrier {σ τ : Rat} (h : MultiStageDescentDeriv σ τ) :
    σ * σ + τ * τ ≤ 1 ∧
    (∀ B_pair : Rat, 0 < B_pair → 1 ≤ B_pair * (σ * τ) → (2 : Rat) ≤ B_pair) ∧
    (∀ (B mu lam nu : Rat) (wn wd : Nat),
      0 < B →
      IsBelowKappa ((1 : Rat) / 2) mu wn wd lam →
      lam ≤ σ → 0 < nu → nu ≤ τ →
      1 ≤ B ^ (wn + wd) * (lam ^ wd * (nu ^ wd * mu ^ wn)) →
      (23 : Rat) / 10 < B) := by
  obtain ⟨_hσ0, _hσ1, _hτ0, _hτ1, hcirc⟩ := multiStageDescentDeriv_circle h
  refine ⟨hcirc, ?_, ?_⟩
  · intro B_pair hB0 hB_ge
    have h2st : 2 * (σ * τ) ≤ 1 := by
      have hsq : 0 ≤ (σ - τ) * (σ - τ) := rat_sq_nonneg (σ - τ)
      grind only
    have hm := rat_mul_le_mul_left h2st (by grind only : 0 ≤ B_pair)
    grind only
  · intro B mu lam nu wn wd hB0 hkap hlam_s hnu0 hnu_t hB_ineq
    obtain ⟨_, _, hmu0, hmu1, hlam0, _hwn1, _hwd1⟩ := isBelowKappa_params hkap
    have hkap0 := isBelowKappa_lt_zero_eta hkap
    clear hkap h
    have hln_circ : lam * lam + nu * nu ≤ 1 := by
      have hs := rat_mul_le_mul hlam_s hlam_s (by grind only) (by grind only)
      have ht := rat_mul_le_mul hnu_t hnu_t (by grind only) (by grind only)
      grind only
    have hlam2_le1 : lam ^ 2 ≤ 1 := by
      simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
      have hnu_sq_nn : 0 ≤ nu * nu := rat_sq_nonneg nu
      grind only
    have hnu2_le : nu ^ 2 ≤ 1 - lam ^ 2 := by
      simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; grind only
    -- `lam^2 * nu^6 ≤ lam^2 * (1 - lam^2)^3 ≤ 27 / 256`:
    have hln26 : lam ^ 2 * nu ^ 6 ≤ (27 : Rat) / 256 := by
      have h6 : 6 = 2 * 3 := rfl
      rw [h6, rat_pow_mul nu 2 3]
      have hp := rat_pow_le_pow (rat_pow_nonneg (by grind only) 2) hnu2_le 3
      have hm := rat_mul_le_mul_left hp (rat_pow_nonneg (by grind only : 0 ≤ lam) 2)
      have ham := am_gm_two_blocks (a := 1) (b := 3) (by decide)
        (x := lam ^ 2) (y := (1 - lam ^ 2) / 3)
        (rat_pow_nonneg (by grind only) 2) (rat_div_nonneg (by grind only) (by grind only))
      have hmean : (((1 : Nat) : Rat) * (lam ^ 2) + ((3 : Nat) : Rat) * ((1 - lam ^ 2) / 3)) /
          ((1 + 3 : Nat) : Rat) = (1 : Rat) / 4 := by
        have hc1 : ((1 : Nat) : Rat) = 1 := by exact_mod_cast rfl
        have hc3 : ((3 : Nat) : Rat) = 3 := by exact_mod_cast rfl
        have hc4 : ((1 + 3 : Nat) : Rat) = 4 := by exact_mod_cast rfl
        rw [hc1, hc3, hc4]; grind only
      rw [hmean, Rat.pow_one, rat_div_pow (1 - lam ^ 2) 3 (by grind only) 3,
          rat_div_pow 1 4 (by grind only) 4, rat_one_pow] at ham
      have h3p : (3 : Rat) ^ 3 = 27 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind only
      have h4p : (4 : Rat) ^ 4 = 256 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind only
      rw [h3p, h4p] at ham
      have hlam_am : lam ^ 2 * (1 - lam ^ 2) ^ 3 ≤ (27 : Rat) / 256 := by grind only
      exact Rat.le_trans hm hlam_am
    -- `(1 - mu)^2 * mu^3 ≤ 108 / 3125`, hence `(1 - mu)^4 * mu^6 ≤ 11664 / 9765625`:
    have hmu46 : (1 - mu) ^ 4 * mu ^ 6 ≤ (11664 : Rat) / 9765625 := by
      have ham := am_gm_two_blocks (a := 2) (b := 3) (by decide)
        (x := (1 - mu) / 2) (y := mu / 3) (by grind only) (by grind only)
      have hmean : (((2 : Nat) : Rat) * ((1 - mu) / 2) + ((3 : Nat) : Rat) * (mu / 3)) /
          ((2 + 3 : Nat) : Rat) = (1 : Rat) / 5 := by
        have hc2 : ((2 : Nat) : Rat) = 2 := by exact_mod_cast rfl
        have hc3 : ((3 : Nat) : Rat) = 3 := by exact_mod_cast rfl
        have hc5 : ((2 + 3 : Nat) : Rat) = 5 := by exact_mod_cast rfl
        rw [hc2, hc3, hc5]; grind only
      rw [hmean, rat_div_pow (1 - mu) 2 (by grind only) 2,
          rat_div_pow mu 3 (by grind only) 3,
          rat_div_pow 1 5 (by grind only) 5, rat_one_pow] at ham
      have h2p : (2 : Rat) ^ 2 = 4 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind only
      have h3p : (3 : Rat) ^ 3 = 27 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind only
      have h5p : (5 : Rat) ^ 5 = 3125 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind only
      rw [h2p, h3p, h5p] at ham
      have h23 : (1 - mu) ^ 2 * mu ^ 3 ≤ (108 : Rat) / 3125 := by grind only
      have hnn : 0 ≤ (1 - mu) ^ 2 * mu ^ 3 :=
        Rat.mul_nonneg (rat_pow_nonneg (by grind only) 2) (rat_pow_nonneg (by grind only) 3)
      have hsq := rat_mul_le_mul h23 h23 hnn (by grind only)
      have hlhs : ((1 - mu) ^ 2 * mu ^ 3) * ((1 - mu) ^ 2 * mu ^ 3) = (1 - mu) ^ 4 * mu ^ 6 := by
        have h4 : 4 = 2 + 2 := rfl
        have h6 : 6 = 3 + 3 := rfl
        rw [h4, h6, rat_pow_add (1 - mu) 2 2, rat_pow_add mu 3 3]
        grind only
      rw [hlhs] at hsq
      grind only
    -- Raise `1 ≤ B ^ (wn + wd) * (lam ^ wd * (nu ^ wd * mu ^ wn))` to the 6th power:
    have hp6 := rat_pow_le_pow (by grind only) hB_ineq 6
    rw [rat_one_pow, rat_mul_pow, rat_mul_pow, rat_mul_pow] at hp6
    have hfac6_lt : (lam ^ wd) ^ 6 * ((nu ^ wd) ^ 6 * (mu ^ wn) ^ 6) <
        (((10 : Rat) / 23) ^ 6) ^ (wn + wd) := by
      have hlam_split : (lam ^ wd) ^ 6 = (lam ^ 2) ^ wd * (lam ^ wd) ^ 4 := by
        rw [← rat_pow_mul lam wd 6, ← rat_pow_mul lam 2 wd, ← rat_pow_mul lam wd 4,
            ← rat_pow_add lam (2 * wd) (wd * 4)]
        have hexp : wd * 6 = 2 * wd + wd * 4 := by omega
        rw [hexp]
      have hnu_swap : (nu ^ wd) ^ 6 = (nu ^ 6) ^ wd := by
        rw [← rat_pow_mul, Nat.mul_comm wd 6, rat_pow_mul]
      have hmu_swap : (mu ^ wn) ^ 6 = (mu ^ 6) ^ wn := by
        rw [← rat_pow_mul, Nat.mul_comm wn 6, rat_pow_mul]
      rw [hlam_split, hnu_swap, hmu_swap]
      have hkap4 : (lam ^ wd) ^ 4 < ((1 - mu) ^ wn * ((1 : Rat) / 2) ^ wd) ^ 4 :=
        rat_pow_lt_pow (rat_pow_nonneg (by grind only) wd) hkap0 (by decide : 1 ≤ 4)
      have h1 : (lam ^ 2) ^ wd * (nu ^ 6) ^ wd ≤ ((27 : Rat) / 256) ^ wd := by
        rw [← rat_mul_pow (lam ^ 2) (nu ^ 6) wd]
        exact rat_pow_le_pow (Rat.mul_nonneg (rat_pow_nonneg (by grind only) 2) (rat_pow_nonneg (by grind only) 6))
          hln26 wd
      have hpos_ln : 0 < (lam ^ 2) ^ wd * (nu ^ 6) ^ wd :=
        Rat.mul_pos (rat_pow_pos (rat_pow_pos hlam0 2) wd) (rat_pow_pos (rat_pow_pos hnu0 6) wd)
      have hpos_mu : 0 < (mu ^ 6) ^ wn := rat_pow_pos (rat_pow_pos hmu0 6) wn
      have hrearr1 : ((lam ^ 2) ^ wd * (lam ^ wd) ^ 4) * ((nu ^ 6) ^ wd * (mu ^ 6) ^ wn) =
          ((lam ^ 2) ^ wd * (nu ^ 6) ^ wd) * ((lam ^ wd) ^ 4 * (mu ^ 6) ^ wn) := by grind only
      rw [hrearr1]
      have hlt_step : ((lam ^ 2) ^ wd * (nu ^ 6) ^ wd) * ((lam ^ wd) ^ 4 * (mu ^ 6) ^ wn) <
          ((27 : Rat) / 256) ^ wd *
            ((((1 - mu) ^ wn * ((1 : Rat) / 2) ^ wd) ^ 4) * (mu ^ 6) ^ wn) := by
        have hm_a := rat_mul_lt_mul_right hkap4 hpos_mu
        have hm_b := rat_mul_lt_mul_left hm_a hpos_ln
        have hm_c := rat_mul_le_mul_right h1
          (Rat.mul_nonneg
            (rat_pow_nonneg
              (Rat.mul_nonneg
                (rat_pow_nonneg (by grind only : 0 ≤ 1 - mu) wn)
                (rat_pow_nonneg (by grind only : 0 ≤ (1 : Rat) / 2) wd))
              4)
            (sb_le_of_lt hpos_mu))
        exact sb_lt_of_lt_of_le hm_b hm_c
      have hrhs_rearr : ((27 : Rat) / 256) ^ wd *
          ((((1 - mu) ^ wn * ((1 : Rat) / 2) ^ wd) ^ 4) * (mu ^ 6) ^ wn) =
          (((27 : Rat) / 256) * (((1 : Rat) / 2) ^ 4)) ^ wd *
          ((1 - mu) ^ 4 * mu ^ 6) ^ wn := by
        rw [rat_mul_pow ((1 - mu) ^ wn) (((1 : Rat) / 2) ^ wd) 4,
            ← rat_pow_mul (1 - mu) wn 4, Nat.mul_comm wn 4, rat_pow_mul (1 - mu) 4 wn,
            ← rat_pow_mul ((1 : Rat) / 2) wd 4, Nat.mul_comm wd 4, rat_pow_mul ((1 : Rat) / 2) 4 wd,
            rat_mul_pow ((27 : Rat) / 256) (((1 : Rat) / 2) ^ 4) wd,
            rat_mul_pow ((1 - mu) ^ 4) (mu ^ 6) wn]
        grind only
      rw [hrhs_rearr] at hlt_step
      have hwd_base : ((27 : Rat) / 256) * (((1 : Rat) / 2) ^ 4) ≤ ((10 : Rat) / 23) ^ 6 := by
        have h2_4 : ((1 : Rat) / 2) ^ 4 = (1 : Rat) / 16 := by
          simp only [Rat.pow_succ, Rat.pow_zero]; grind only
        rw [h2_4, rat_div_pow 10 23 (by grind only) 6]
        have h10_6 : (10 : Rat) ^ 6 = ((10 ^ 6 : Nat) : Rat) := by exact_mod_cast rfl
        have h23_6 : (23 : Rat) ^ 6 = ((23 ^ 6 : Nat) : Rat) := by exact_mod_cast rfl
        rw [h10_6, h23_6]
        have hl : ((27 : Rat) / 256) * ((1 : Rat) / 16) = ((27 : Nat) : Rat) / ((4096 : Nat) : Rat) := by
          have hc1 : ((27 : Nat) : Rat) = 27 := by exact_mod_cast rfl
          have hc2 : ((4096 : Nat) : Rat) = 4096 := by exact_mod_cast rfl
          rw [hc1, hc2]; grind only
        rw [hl, rat_div_le_iff (by exact_mod_cast (by decide : 0 < 4096))]
        have h23_pos : (0 : Rat) < ((23 ^ 6 : Nat) : Rat) := by exact_mod_cast (by decide : 0 < 23 ^ 6)
        apply rat_le_of_mul_le_mul_left h23_pos
        have hr_c : ((23 ^ 6 : Nat) : Rat) * ((((10 ^ 6 : Nat) : Rat) / ((23 ^ 6 : Nat) : Rat)) * ((4096 : Nat) : Rat)) =
            ((10 ^ 6 * 4096 : Nat) : Rat) := by
          have hne : ((23 ^ 6 : Nat) : Rat) ≠ 0 := by grind only
          have hcm : ((10 ^ 6 * 4096 : Nat) : Rat) = ((10 ^ 6 : Nat) : Rat) * ((4096 : Nat) : Rat) := by exact_mod_cast rfl
          rw [hcm]; grind only
        have hl_c : ((23 ^ 6 : Nat) : Rat) * ((27 : Nat) : Rat) = ((23 ^ 6 * 27 : Nat) : Rat) := by exact_mod_cast rfl
        rw [hr_c, hl_c]
        exact_mod_cast (by decide : 23 ^ 6 * 27 ≤ 10 ^ 6 * 4096)
      have hwn_base : (11664 : Rat) / 9765625 ≤ ((10 : Rat) / 23) ^ 6 := by
        rw [rat_div_pow 10 23 (by grind only) 6]
        have h10_6 : (10 : Rat) ^ 6 = ((10 ^ 6 : Nat) : Rat) := by exact_mod_cast rfl
        have h23_6 : (23 : Rat) ^ 6 = ((23 ^ 6 : Nat) : Rat) := by exact_mod_cast rfl
        rw [h10_6, h23_6]
        have hl : (11664 : Rat) / 9765625 = ((11664 : Nat) : Rat) / ((9765625 : Nat) : Rat) := by
          have hc1 : ((11664 : Nat) : Rat) = 11664 := by exact_mod_cast rfl
          have hc2 : ((9765625 : Nat) : Rat) = 9765625 := by exact_mod_cast rfl
          rw [hc1, hc2]
        rw [hl, rat_div_le_iff (by exact_mod_cast (by decide : 0 < 9765625))]
        have h23_pos : (0 : Rat) < ((23 ^ 6 : Nat) : Rat) := by exact_mod_cast (by decide : 0 < 23 ^ 6)
        apply rat_le_of_mul_le_mul_left h23_pos
        have hr_c : ((23 ^ 6 : Nat) : Rat) * ((((10 ^ 6 : Nat) : Rat) / ((23 ^ 6 : Nat) : Rat)) * ((9765625 : Nat) : Rat)) =
            ((10 ^ 6 * 9765625 : Nat) : Rat) := by
          have hne : ((23 ^ 6 : Nat) : Rat) ≠ 0 := by grind only
          have hcm : ((10 ^ 6 * 9765625 : Nat) : Rat) = ((10 ^ 6 : Nat) : Rat) * ((9765625 : Nat) : Rat) := by exact_mod_cast rfl
          rw [hcm]; grind only
        have hl_c : ((23 ^ 6 : Nat) : Rat) * ((11664 : Nat) : Rat) = ((23 ^ 6 * 11664 : Nat) : Rat) := by exact_mod_cast rfl
        rw [hr_c, hl_c]
        exact_mod_cast (by decide : 23 ^ 6 * 11664 ≤ 10 ^ 6 * 9765625)
      have hp_wd := rat_pow_le_pow
        (Rat.mul_nonneg (by grind only) (rat_pow_nonneg (by grind only) 4)) hwd_base wd
      have hp_wn := rat_pow_le_pow
        (Rat.mul_nonneg (rat_pow_nonneg (by grind only) 4) (rat_pow_nonneg (by grind only) 6))
        (Rat.le_trans hmu46 hwn_base) wn
      have hm_comb := rat_mul_le_mul hp_wd hp_wn
        (rat_pow_nonneg (Rat.mul_nonneg (by grind only) (rat_pow_nonneg (by grind only) 4)) wd)
        (rat_pow_nonneg (rat_pow_nonneg (by grind only) 6) wn)
      rw [Nat.add_comm wn wd, rat_pow_add (((10 : Rat) / 23) ^ 6) wd wn]
      exact sb_lt_of_lt_of_le hlt_step hm_comb
    have hB6_pos : 0 < (B ^ (wn + wd)) ^ 6 := rat_pow_pos (rat_pow_pos hB0 _) 6
    have hlt_B := sb_lt_of_le_of_lt hp6 (rat_mul_lt_mul_left hfac6_lt hB6_pos)
    rw [← rat_pow_mul (((10 : Rat) / 23)) 6 (wn + wd), Nat.mul_comm 6 (wn + wd),
        rat_pow_mul (((10 : Rat) / 23)) (wn + wd) 6,
        ← rat_mul_pow (B ^ (wn + wd)) (((10 : Rat) / 23) ^ (wn + wd)) 6,
        ← rat_mul_pow B ((10 : Rat) / 23) (wn + wd),
        ← rat_pow_mul (B * ((10 : Rat) / 23)) (wn + wd) 6] at hlt_B
    have h1_lt : 1 < B * ((10 : Rat) / 23) := by
      have hp1 : (1 : Rat) ^ ((wn + wd) * 6) < (B * ((10 : Rat) / 23)) ^ ((wn + wd) * 6) := by
        rw [rat_one_pow]; exact hlt_B
      exact rat_lt_of_pow_lt_pow (by grind only) (Rat.mul_nonneg (by grind only) (by grind only)) hp1
    grind only

end KimLiuRamsey
