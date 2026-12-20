/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ShiftStep
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the shift step of Lemma 8

The curve `r₁(q) = min(1/4 + 3q/2, 2(1 - q))` is concave and continuous, increasing on
`[0, 1/2]` and linear from `(1/2, 1)` to `(1, 0)`, with `r₁(0) = 1/4 > 0`. It has the shape of
the source's Lemma 2 with `a = 1/2`.

* **Values of a positive shift.** At the cut `z = 1/4` (`r₁(z) = 5/8`), the shifted curve is
  `3q/2` before the kink `a - z = 1/4` and `(1 - q)/2` after: `3/16` at `q = 1/8`, `3/8` at the
  kink, `3/16` at `q = 5/8` and `0` at `1`.
* **Boundaries.** At `z = 0` the shift is the chop; at `z = a` it is zero on `[0, 1]`.
* **One step at `p = 2`, `s = 1/2`.** The cut meets `2 · 1/4 ≤ 5/8`. The buyer accepts with
  probability `1/2` before the shift (`2q ≤ r₁(q)` exactly on `[0, 1/2]`) and `0` afterwards.
  For the two independent value laws, the probability that neither accepts rises from `2/5` to
  `16/25`, so revenue at this price falls from `6/5` to `18/25`.
* **Control: `p z ≤ r(z)` cannot be dropped.** At `z = a = 1/2`, `p = 3`, `s = 1/2`, every other
  hypothesis holds but `3 · 1/2 > r₁(1/2) = 1`, and the conclusion fails: `5/7 > 2/3`.
* **Lemma 29.** `a = 1/2`, `R = 3/4`, `s = 1/2` satisfies the premise; with `s = 0` instead of
  `s ≥ 1/2`, `R = 1` satisfies the premise but `R - s = 1 > a`.
* **The special buyer.** `p/(p + b)` is the refusal probability of the curve `b (1 - q)`.
* **A supplied `a` that is no monopoly quantile.** For `r(q) = q`, `a = 1/2` and the cut `1/4`, the
  shape results apply: the shifted curve is concave, equals `q` on `[0, 1/4]` and `(1 - q)/3`
  after. Yet `r(1) = 1 > r(1/2)`, so the maximum of `r` is at `1`, not at `a`. The refusal
  comparison does not apply: `r` is not linear from `(1/2, r(1/2))` to `(1, 0)`.
-/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.ShiftStep

/-- An affine function is concave on `[0, 1]`. -/
private theorem concaveOn_affine (c m : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => c + m * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ s t _ _ hst => by
    simp only [smul_eq_mul]
    rw [show t = 1 - s by linarith]
    apply le_of_eq; ring⟩

/-- The test curve. -/
noncomputable abbrev r₁ (q : ℝ) : ℝ := min (1 / 4 + 3 / 2 * q) (2 * (1 - q))

theorem r₁_of_le {q : ℝ} (hq : q ≤ 1 / 2) : r₁ q = 1 / 4 + 3 / 2 * q :=
  min_eq_left (by linarith)

theorem r₁_of_ge {q : ℝ} (hq : 1 / 2 ≤ q) : r₁ q = 2 * (1 - q) :=
  min_eq_right (by linarith)

theorem hr : ConcaveOn ℝ (Icc 0 1) r₁ := by
  have h := (concaveOn_affine (1 / 4) (3 / 2)).inf (concaveOn_affine 2 (-2))
  refine h.congr fun q _ => ?_
  show min _ _ = min _ _
  congr 1; ring

theorem hc : ContinuousOn r₁ (Icc 0 1) := by fun_prop

theorem hmono : MonotoneOn r₁ (Icc 0 (1 / 2)) := fun x hx y hy hxy => by
  rw [r₁_of_le hx.2, r₁_of_le hy.2]; linarith

theorem hlin : ∀ q ∈ Icc (1 / 2 : ℝ) 1, r₁ q = r₁ (1 / 2) * (1 - q) / (1 - 1 / 2) := by
  intro q hq
  rw [r₁_of_ge hq.1, r₁_of_le le_rfl]; ring

theorem ha1 : (1 / 2 : ℝ) < 1 := by norm_num

/-! ### A positive shift -/

theorem shift_values :
    shift r₁ (1 / 2) (1 / 4) (1 / 8) = 3 / 16 ∧ shift r₁ (1 / 2) (1 / 4) (1 / 4) = 3 / 8 ∧
      shift r₁ (1 / 2) (1 / 4) (5 / 8) = 3 / 16 ∧ shift r₁ (1 / 2) (1 / 4) 1 = 0 := by
  have hz0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hza : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shift_eq_of_le hr ha1 hz0 hza hmono (by norm_num) (by norm_num), r₁_of_le (by norm_num),
      r₁_of_le (by norm_num)]; norm_num
  · rw [shift_eq_of_le hr ha1 hz0 hza hmono (by norm_num) (by norm_num), r₁_of_le (by norm_num),
      r₁_of_le (by norm_num)]; norm_num
  · rw [shift_eq_of_ge hr ha1 hz0 hza hmono (by norm_num) (by norm_num), r₁_of_le le_rfl,
      r₁_of_le (by norm_num)]; norm_num
  · rw [shift_eq_of_ge hr ha1 hz0 hza hmono (by norm_num) le_rfl, r₁_of_le le_rfl,
      r₁_of_le (by norm_num)]; norm_num

/-- The shifted curve on all of `[0, 1]`. -/
theorem shift_quarter {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    shift r₁ (1 / 2) (1 / 4) q = if q ≤ 1 / 4 then 3 / 2 * q else (1 - q) / 2 := by
  split_ifs with h
  · rw [shift_eq_of_le hr ha1 (by norm_num) (by norm_num) hmono hq.1 (by linarith),
      r₁_of_le (by linarith), r₁_of_le (by norm_num)]; ring
  · rw [shift_eq_of_ge hr ha1 (by norm_num) (by norm_num) hmono (by linarith) hq.2,
      r₁_of_le le_rfl, r₁_of_le (by norm_num)]; ring

/-! ### Boundaries -/

/-- At `z = 0` the shift is the chop, and removes only `r₁(0) = 1/4`. -/
example : shift r₁ (1 / 2) 0 = chop r₁ (1 / 2) ∧ shift r₁ (1 / 2) 0 (1 / 4) = 3 / 8 := by
  refine ⟨shift_cut_zero, ?_⟩
  rw [shift_eq_of_le hr ha1 le_rfl (by norm_num) hmono (by norm_num) (by norm_num),
    r₁_of_le (by norm_num), r₁_of_le (by norm_num)]; norm_num

/-- At `z = a` the shifted curve is `0` on `[0, 1]`. -/
theorem shift_self {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : shift r₁ (1 / 2) (1 / 2) q = 0 := by
  rw [shift_eq_of_ge hr ha1 (by norm_num) le_rfl hmono (by linarith [hq.1]) hq.2]; ring

/-! ### Selling quantiles -/

theorem sell_r₁_two : sellQuantile r₁ 2 = 1 / 2 := by
  have : sellSet r₁ 2 = Icc 0 (1 / 2) := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      refine ⟨h0, ?_⟩
      by_contra hq; push Not at hq
      rw [r₁_of_ge hq.le] at h; linarith
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, by linarith⟩, by rw [r₁_of_le h1]; linarith⟩
  rw [sellQuantile, this, csSup_Icc (by norm_num)]

theorem sell_r₁_three : sellQuantile r₁ 3 = 1 / 6 := by
  have : sellSet r₁ 3 = Icc 0 (1 / 6) := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      refine ⟨h0, ?_⟩
      rcases le_or_gt q (1 / 2) with hq | hq
      · rw [r₁_of_le hq] at h; linarith
      · rw [r₁_of_ge hq.le] at h; linarith
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, by linarith⟩, by rw [r₁_of_le (by linarith)]; linarith⟩
  rw [sellQuantile, this, csSup_Icc (by norm_num)]

theorem sell_shift_two : sellQuantile (shift r₁ (1 / 2) (1 / 4)) 2 = 0 := by
  have : sellSet (shift r₁ (1 / 2) (1 / 4)) 2 = {0} := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hq, h⟩
      rw [shift_quarter hq] at h
      split_ifs at h with h4
      · linarith [hq.1]
      · linarith [hq.1]
    · rintro rfl
      exact ⟨⟨le_rfl, zero_le_one⟩, by rw [shift_quarter ⟨le_rfl, zero_le_one⟩]; norm_num⟩
  rw [sellQuantile, this, csSup_singleton]

theorem sell_shift_self (p : ℝ) (hp : 0 < p) : sellQuantile (shift r₁ (1 / 2) (1 / 2)) p = 0 := by
  have : sellSet (shift r₁ (1 / 2) (1 / 2)) p = {0} := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hq, h⟩
      rw [shift_self hq] at h
      nlinarith [hq.1]
    · rintro rfl
      exact ⟨⟨le_rfl, zero_le_one⟩, by rw [shift_self ⟨le_rfl, zero_le_one⟩]; norm_num⟩
  rw [sellQuantile, this, csSup_singleton]

/-! ### One step -/

/-- **One step at `p = 2`, `s = 1/2`**, and its actual values `2/5 ≤ 16/25`. -/
theorem step_two :
    2 / (2 + 1 / 2) * (1 - sellQuantile r₁ 2) ≤
        2 / (2 + (1 / 2 + r₁ (1 / 4))) * (1 - sellQuantile (shift r₁ (1 / 2) (1 / 4)) 2) ∧
      2 / (2 + 1 / 2) * (1 - sellQuantile r₁ 2) = 2 / 5 ∧
      2 / (2 + (1 / 2 + r₁ (1 / 4))) * (1 - sellQuantile (shift r₁ (1 / 2) (1 / 4)) 2) =
        16 / 25 := by
  have hrz : r₁ (1 / 4) = 5 / 8 := by rw [r₁_of_le (by norm_num)]; norm_num
  refine ⟨shift_feasible hr hc (by rw [r₁_of_le (by norm_num)]; norm_num) (by norm_num) ha1 hmono
    hlin (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hrz]; norm_num)
    (by rw [hrz, r₁_of_le le_rfl]; norm_num), ?_, ?_⟩
  · rw [sell_r₁_two]; norm_num
  · rw [sell_shift_two, hrz]; norm_num

/-- **Control: `p z ≤ r(z)` is needed.** At `z = a = 1/2`, `p = 3`, `s = 1/2` the linear-case
premise holds, `3 · 1/2 > r₁(1/2)`, and the conclusion of `shift_feasible` fails. -/
theorem step_fails_without_sale :
    r₁ (1 / 2) - 1 / 2 - r₁ (1 / 2) ≤ 3 * (1 / 2 - 1 / 2) ∧ ¬ (3 * (1 / 2 : ℝ) ≤ r₁ (1 / 2)) ∧
      ¬ (3 / (3 + 1 / 2) * (1 - sellQuantile r₁ 3) ≤
        3 / (3 + (1 / 2 + r₁ (1 / 2))) * (1 - sellQuantile (shift r₁ (1 / 2) (1 / 2)) 3)) := by
  have h1 : r₁ (1 / 2) = 1 := by rw [r₁_of_le le_rfl]; norm_num
  refine ⟨by rw [h1]; norm_num, by rw [h1]; norm_num, ?_⟩
  rw [sell_r₁_three, sell_shift_self 3 (by norm_num), h1]; norm_num

/-! ### Lemma 29 -/

example : (3 / 4 : ℝ) - 1 / 2 ≤ 1 / 2 :=
  lemma29 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)

/-- **Control: `s ≥ 1/2` is needed.** With `s = 0`, `a = 1/2`, `R = 1` the premise holds but
`R - s ≤ a` fails. -/
example : (1 : ℝ) / (1 / 2) * (1 - 1 / (1 / 2) / (1 / (1 / 2) + 0) * (1 - 1 / 2)) ≤ 1 ∧
    ¬ ((1 : ℝ) - 0 ≤ 1 / 2) := by norm_num

/-! ### The special buyer -/

/-- The factor `p/(p + b)` is the refusal probability of the special curve `b (1 - q)`. -/
example : 1 - sellQuantile (fun q => (1 / 2 : ℝ) * (1 - q)) 2 = 2 / (2 + 1 / 2) := by
  rw [sellQuantile_equalRevenue (by norm_num) (by norm_num)]; norm_num

/-! ### Independent buyers at the common price `2` -/

open MeasureTheory

private lemma below_two {r : ℝ → ℝ} (hcav : ConcaveOn ℝ (Icc 0 1) r)
    (hcont : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) :
    (valueLaw r).real (Iio 2) = 1 - sellQuantile r 2 := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ,
    valueLaw_real_Ici hcav hcont h0]

private lemma special_below_two {s : ℝ} (hs : 0 ≤ s) :
    (valueLaw (fun q => s * (1 - q))).real (Iio 2) = 2 / (2 + s) := by
  have hcav : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun q => s * (1 - q)) :=
    (concaveOn_affine s (-s)).congr (fun q _ => by dsimp; ring)
  rw [below_two hcav (by fun_prop) (by simpa using hs), sellQuantile_equalRevenue hs (by norm_num)]
  have hd : (2 : ℝ) + s ≠ 0 := by linarith
  field_simp [hd]
  ring

private noncomputable def neitherAtTwo (s : ℝ) (r : ℝ → ℝ) : ℝ :=
  ((valueLaw (fun q => s * (1 - q))).prod (valueLaw r)).real (Iio 2 ×ˢ Iio 2)

private lemma neitherAtTwo_eq (s : ℝ) (r : ℝ → ℝ) :
    neitherAtTwo s r = (valueLaw (fun q => s * (1 - q))).real (Iio 2) *
      (valueLaw r).real (Iio 2) := by
  simp only [neitherAtTwo, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

/-- Actual no-sale probabilities under the two product laws, with `s + r₁(1/4) = 9/8`. -/
theorem noSale_before_after : neitherAtTwo (1 / 2) r₁ = 2 / 5 ∧
    neitherAtTwo (1 / 2 + r₁ (1 / 4)) (shift r₁ (1 / 2) (1 / 4)) = 16 / 25 := by
  have h0 : 0 ≤ r₁ 0 := by rw [r₁_of_le (by norm_num)]; norm_num
  have hrz : r₁ (1 / 4) = 5 / 8 := by rw [r₁_of_le (by norm_num)]; norm_num
  have hcs := concaveOn_shift hr ha1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hmono
  have hct := continuousOn_shift hc ha1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  have hz := shift_zero hr ha1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hmono
  constructor
  · rw [neitherAtTwo_eq, special_below_two (by norm_num), below_two hr hc h0, sell_r₁_two]
    norm_num
  · rw [hrz, neitherAtTwo_eq, special_below_two (by norm_num), below_two hcs hct hz.ge,
      sell_shift_two]
    norm_num

example : 2 * (1 - neitherAtTwo (1 / 2) r₁) = 6 / 5 ∧
    2 * (1 - neitherAtTwo (1 / 2 + r₁ (1 / 4)) (shift r₁ (1 / 2) (1 / 4))) = 18 / 25 := by
  rw [noSale_before_after.1, noSale_before_after.2]
  norm_num

/-! ### Virtual quantiles -/

example : virtualQuantile (shift r₁ (1 / 2) (1 / 4)) 1 ≤ virtualQuantile r₁ 1 :=
  virtualQuantile_shift_le hr ha1 (by norm_num) (by norm_num) hmono one_pos

/-! ### A supplied `a` that is not a monopoly quantile -/

/-- The identity curve. -/
noncomputable abbrev rId (q : ℝ) : ℝ := q

theorem rId_concave : ConcaveOn ℝ (Icc 0 1) rId :=
  (concaveOn_affine 0 1).congr fun q _ => by simp

theorem rId_mono : MonotoneOn rId (Icc 0 (1 / 2)) := fun _ _ _ _ h => h

/-- The shape results hold for `r(q) = q`, `a = 1/2` and the cut `1/4`, although `r(1) > r(a)`. -/
theorem shift_rId :
    ConcaveOn ℝ (Icc 0 1) (shift rId (1 / 2) (1 / 4)) ∧
      shift rId (1 / 2) (1 / 4) (1 / 8) = 1 / 8 ∧
      shift rId (1 / 2) (1 / 4) (5 / 8) = 1 / 8 ∧ rId 1 > rId (1 / 2) := by
  have hz0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hza : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨concaveOn_shift rId_concave ha1 hz0 hza rId_mono, ?_, ?_, by norm_num⟩
  · rw [shift_eq_of_le rId_concave ha1 hz0 hza rId_mono (by norm_num) (by norm_num)]; norm_num
  · rw [shift_eq_of_ge rId_concave ha1 hz0 hza rId_mono (by norm_num) (by norm_num)]; norm_num

/-- The tail hypothesis of `shift_feasible` fails for `r(q) = q` and `a = 1/2`: at `q = 1` the
curve is `1`, the line through `(1/2, 1/2)` and `(1, 0)` is `0`. -/
theorem rId_not_linear :
    ¬ ∀ q ∈ Icc (1 / 2 : ℝ) 1, rId q = rId (1 / 2) * (1 - q) / (1 - 1 / 2) := by
  intro h
  have := h 1 ⟨by norm_num, le_rfl⟩
  norm_num at this

-- The identity curve has virtual value exactly `1`. An inclusive upper tail at its atom
-- cannot be obtained by subtracting the usual right-continuous CDF from `1` at that point.
example : (virtualLaw rId).real (Ici 1) = 1 ∧ (virtualLaw rId).real (Iio 1) = 0 ∧
    (virtualLaw rId).real (Iic 1) = 1 := by
  have hs : rightSlope rId = fun _ => 1 := by
    funext u
    exact derivWithin_id u (Ioi u) (uniqueDiffWithinAt_Ioi u)
  have hd : virtualLaw rId = MeasureTheory.Measure.dirac (1 : ℝ) := by
    rw [virtualLaw, hs, MeasureTheory.Measure.map_const]
    simp
  rw [hd]
  simp [MeasureTheory.measureReal_def, Set.indicator]

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.shift_feasible'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shift_feasible

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualQuantile_shift_le'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms virtualQuantile_shift_le

end MathlibExtTest.GameTheory.MechanismDesign.ShiftStep
