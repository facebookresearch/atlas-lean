/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.MainLemma4Threshold

/-! # Checks for Main Lemma 4 at a virtual threshold

* A kinked curve `r q = min q (1/2)`: right slope `1` on `(0, 1/2)` and `0` on `[1/2, 1)`.
  - At `y = 1` the slope `1` plateau `[0, 1/2]` is a tie: `q_1 = 1/2` is its right end, `0` is
    its left end, both maximize `r(q) - q`, and the threshold identity gives `0` at both.
  - At `y = 1/2` (between the two slopes) `q_y = 1/2` and the identity gives `1/4`.
  - At `y = 2` no slope reaches `y`: `q_2 = 0` and the identity gives `r(0) = 0`.
  - At `y = 0` and `y = -1`, outside the domain `y > 0` of `sub_mul_le_virtualQuantile`, the
    real-threshold form still applies with `q_y = 1`.
* A concave curve that jumps down at `0` (`-1` at `0`, `q` elsewhere), not continuous on `[0, 1]`:
  at `y = 2`, `q_2 = 0` is not a maximizer of `r(q) - 2 q`.
* Scalar DIMINISH update `diminishSale` and rational transform `gBar` at `D = log 2`, `p = 3`,
  `s = 1/2`: `diminishSale = 1/4` and `gBar (1/2) (1/2) 3 1 = 1/2`, verified against
  `mul_diminishSale_eq`.
-/

open Real Set Filter Topology MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.MainLemma4Threshold

/-! ### A kinked curve -/

/-- The kinked curve `min q (1/2)`. -/
noncomputable def rk (q : ℝ) : ℝ := min q (1 / 2)

theorem concaveOn_rk : ConcaveOn ℝ (Icc 0 1) rk :=
  (concaveOn_id (convex_Icc 0 1)).inf (concaveOn_const _ (convex_Icc 0 1))

theorem continuousOn_rk : ContinuousOn rk (Icc 0 1) :=
  (continuous_id.min continuous_const).continuousOn

theorem rightSlope_rk_lt {w : ℝ} (hw : w < 1 / 2) : rightSlope rk w = 1 := by
  have h : HasDerivWithinAt rk 1 (Ioi w) w := by
    refine (hasDerivWithinAt_id w (Ioi w)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hw)] with q hq
      exact min_eq_left (le_of_lt hq)
    · exact min_eq_left hw.le
  exact h.derivWithin (uniqueDiffWithinAt_Ioi w)

theorem rightSlope_rk_ge {w : ℝ} (hw : 1 / 2 ≤ w) : rightSlope rk w = 0 := by
  have h : HasDerivWithinAt rk 0 (Ioi w) w := by
    refine (hasDerivWithinAt_const w (Ioi w) (1 / 2 : ℝ)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q (hq : w < q)
      exact min_eq_right (hw.trans hq.le)
    · exact min_eq_right hw
  exact h.derivWithin (uniqueDiffWithinAt_Ioi w)

theorem virtualSet_rk {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : virtualSet rk y = Ioo 0 (1 / 2) := by
  ext w
  simp only [virtualSet, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨⟨hw0, hw1⟩, h⟩
    refine ⟨hw0, lt_of_not_ge fun hge => ?_⟩
    rw [rightSlope_rk_ge hge] at h
    linarith
  · rintro ⟨hw0, hw1⟩
    exact ⟨⟨hw0, by linarith⟩, by rw [rightSlope_rk_lt hw1]; exact hy1⟩

theorem virtualQuantile_rk {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : virtualQuantile rk y = 1 / 2 := by
  rw [virtualQuantile, virtualSet_rk hy0 hy1, insert_left_Ioo (by norm_num : (0 : ℝ) < 1 / 2)]
  exact csSup_Ico (by norm_num)

theorem virtualQuantile_rk_two : virtualQuantile rk 2 = 0 := by
  have : virtualSet rk 2 = ∅ := by
    ext w
    simp only [virtualSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hw
    rcases lt_or_ge w (1 / 2) with h | h
    · rw [rightSlope_rk_lt h]; norm_num
    · rw [rightSlope_rk_ge h]; norm_num
  rw [virtualQuantile, this, insert_empty_eq, csSup_singleton]

theorem virtualQuantile_rk_one {y : ℝ} (hy : y ≤ 0) : virtualQuantile rk y = 1 := by
  have : virtualSet rk y = Ioo 0 1 := by
    ext w
    simp only [virtualSet, mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    rcases lt_or_ge w (1 / 2) with h | h
    · rw [rightSlope_rk_lt h]; linarith
    · rw [rightSlope_rk_ge h]; exact hy
  rw [virtualQuantile, this, insert_left_Ioo one_pos]
  exact csSup_Ico one_pos

/-- At the tie `y = 1`: `q_1 = 1/2`, the right end of the slope-`1` plateau, and the identity
gives `r(1/2) - 1/2 = 0`. -/
example : rk 0 + ∫ x in Ioi (1 : ℝ), (virtualLaw rk).real (Ici x) = 0 := by
  have h := (integral_virtualTail_threshold concaveOn_rk continuousOn_rk one_pos).2
  rw [virtualQuantile_rk one_pos le_rfl] at h
  rw [h]; norm_num [rk]

/-- At the tie `y = 1` the left end `0` of the plateau is also a maximizer, and the general
threshold identity gives the same value there. -/
example : rk 0 + ∫ x in Ioi (1 : ℝ), (virtualLaw rk).real (Ici x) = rk 0 - 1 * 0 := by
  refine add_setIntegral_virtualLaw_real_Ici_eq_sub concaveOn_rk continuousOn_rk
    ⟨le_rfl, zero_le_one⟩ fun x hx => ?_
  simp only [rk, mul_zero, sub_zero, one_mul]
  norm_num

/-- Between the slopes, `y = 1/2`: `q_y = 1/2` and the identity gives `1/4`. -/
example : rk 0 + ∫ x in Ioi (1 / 2 : ℝ), (virtualLaw rk).real (Ici x) = 1 / 4 := by
  have h := (integral_virtualTail_threshold concaveOn_rk continuousOn_rk
    (by norm_num : (0 : ℝ) < 1 / 2)).2
  rw [virtualQuantile_rk (by norm_num) (by norm_num)] at h
  rw [h]; norm_num [rk]

/-- No slope reaches `y = 2`: `q_2 = 0`, both sides are `r(0) = 0`, and the tail above `2` has
integral `0`. -/
example : ∫ x in Ioi (2 : ℝ), (virtualLaw rk).real (Ici x) = 0 := by
  have h := (integral_virtualTail_threshold concaveOn_rk continuousOn_rk two_pos).2
  rw [virtualQuantile_rk_two] at h
  simpa [rk] using h

/-- At `y = 0` and `y = -1`, outside the domain `y > 0` of `sub_mul_le_virtualQuantile`, the
real-threshold form applies with `q_y = 1`. -/
example (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    rk x - 0 * x ≤ rk 1 - 0 * 1 ∧ rk x - (-1) * x ≤ rk 1 - (-1) * 1 := by
  have h0 := sub_mul_le_virtualQuantile_real concaveOn_rk continuousOn_rk 0 hx
  have h1 := sub_mul_le_virtualQuantile_real concaveOn_rk continuousOn_rk (-1) hx
  rw [virtualQuantile_rk_one le_rfl] at h0
  rw [virtualQuantile_rk_one (by norm_num)] at h1
  exact ⟨h0, h1⟩

/-! ### A concave curve that is not continuous at `0` -/

/-- `-1` at `0` and `q` elsewhere. -/
noncomputable def rb (q : ℝ) : ℝ := if q = 0 then -1 else q

theorem concaveOn_rb : ConcaveOn ℝ (Icc 0 1) rb := by
  refine ⟨convex_Icc 0 1, fun x hx z hz a b ha hb hab => ?_⟩
  simp only [rb, smul_eq_mul]
  by_cases hm : a * x + b * z = 0
  · have hax : a * x = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hz.1]
    have hbz : b * z = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hz.1]
    simp only [hm, ite_true]
    by_cases hx0 : x = 0 <;> by_cases hz0 : z = 0 <;> simp only [hx0, hz0, ite_true, ite_false]
    · nlinarith
    · have : b = 0 := by
        rcases mul_eq_zero.1 hbz with h | h
        · exact h
        · exact absurd h hz0
      subst this; nlinarith
    · have : a = 0 := by
        rcases mul_eq_zero.1 hax with h | h
        · exact h
        · exact absurd h hx0
      subst this; nlinarith
    · have ha0 : a = 0 := by
        rcases mul_eq_zero.1 hax with h | h
        · exact h
        · exact absurd h hx0
      have hb0 : b = 0 := by
        rcases mul_eq_zero.1 hbz with h | h
        · exact h
        · exact absurd h hz0
      linarith
  · simp only [hm, ite_false]
    by_cases hx0 : x = 0 <;> by_cases hz0 : z = 0 <;> simp only [hx0, hz0, ite_true, ite_false] <;>
      nlinarith

theorem rightSlope_rb {w : ℝ} (hw : 0 < w) : rightSlope rb w = 1 := by
  have h : HasDerivWithinAt rb 1 (Ioi w) w := by
    refine (hasDerivWithinAt_id w (Ioi w)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q (hq : w < q)
      simp [rb, (hw.trans hq).ne']
    · simp [rb, hw.ne']
  exact h.derivWithin (uniqueDiffWithinAt_Ioi w)

theorem virtualQuantile_rb_two : virtualQuantile rb 2 = 0 := by
  have : virtualSet rb 2 = ∅ := by
    ext w
    simp only [virtualSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hw
    rw [rightSlope_rb hw.1]; norm_num
  rw [virtualQuantile, this, insert_empty_eq, csSup_singleton]

/-- Without continuity at `0` the virtual quantile need not maximize `r(q) - y q`: at `y = 2`,
`q_2 = 0` gives `-1`, while `q = 1/2` gives `-1/2`. -/
example :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1, rb x - 2 * x ≤ rb (virtualQuantile rb 2) - 2 * virtualQuantile rb 2 := by
  intro h
  have := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [virtualQuantile_rb_two] at this
  norm_num [rb] at this

/-! ### Scalar DIMINISH update `diminishSale` and rational transform `gBar` -/

/-- At `D = log 2`, `p = 3`, `s = 1/2`, `exp (-D) = 1/2`, so
`diminishSale (log 2) 3 (1/2) = 1/4`. -/
example : diminishSale (Real.log 2) 3 (1 / 2) = 1 / 4 := by
  unfold diminishSale diminishCDF
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- At `c = 1/2`, `d = 1/2`, `p = 3`, `g = 1`, `gBar (1/2) (1/2) 3 1 = 1/2`. -/
example : gBar (1 / 2) (1 / 2) 3 1 = 1 / 2 := by
  unfold gBar
  norm_num

/-- The identity `(p - 1) * diminishSale = gBar` at `D = log 2`, `p = 3`, `s = 1/2`: both sides
equal `1/2`, distinguishing `diminishSale = 1/4` from the weighted sale
`(p - 1) * diminishSale = 1/2`. -/
example :
    (3 - 1) * diminishSale (Real.log 2) 3 (1 / 2) =
      gBar (1 - Real.exp (-Real.log 2)) (Real.exp (-Real.log 2)) 3 ((3 - 1) * (1 / 2)) :=
  mul_diminishSale_eq (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.MainLemma4Threshold

/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.sub_mul_le_virtualQuantile_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sub_mul_le_virtualQuantile_real
/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.integral_virtualTail_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_virtualTail_threshold
/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.one_le_rightSlope_of_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_le_rightSlope_of_antitoneOn
/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.antitoneOn_diminishSale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms antitoneOn_diminishSale
/-- info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.antitoneOn_g_of_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms antitoneOn_g_of_C1
