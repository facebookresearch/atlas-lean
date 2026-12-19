/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ValueLawRevenueCurve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the raw revenue curve of a value law

* **A kinked curve.** `f(q) = min (1/4 + q) (1 - q)` is continuous and concave on `[0, 1]` with
  `f(0) = 1/4` and `f(1) = 0`. The price of quantile `1/2` is `1` and of quantile `1` is `0`; the
  raw revenue curve is `f` on `(0, 1]` and regular; its right limit at `0` is `f(0) = 1/4`, while
  its raw value at `0` is `0`, so the identity on `(0, 1]` does not extend to `0`; the law puts
  no mass on negative values.
* **Support needs an endpoint condition.** For the affine curve `r(q) = 1/2 - q` (`r(0) = 1/2 ≥ 0`,
  `r(1) = -1/2`) the law puts probability `1/2` on negative values: the selling quantile at the
  price `0` is `1/2`, found directly from `sellQuantile_mem` and the membership of `1/2`.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.ValueLawRevenueCurve

private lemma affine_concave (s u : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + u * q) :=
  (concaveOn_const s (convex_Icc 0 1)).add ((LinearMap.mul ℝ ℝ u).concaveOn (convex_Icc 0 1))

/-! ### A kinked curve -/

private noncomputable def f (q : ℝ) : ℝ := min (1 / 4 + q) (1 - q)

private lemma f_concave : ConcaveOn ℝ (Icc 0 1) f := by
  refine ((affine_concave (1 / 4) 1).inf (affine_concave 1 (-1))).congr fun q _ => ?_
  change min (1 / 4 + 1 * q) (1 + -1 * q) = min (1 / 4 + q) (1 - q)
  congr 1 <;> ring

private lemma f_cont : ContinuousOn f (Icc 0 1) := by unfold f; fun_prop
private lemma f0 : 0 ≤ f 0 := by norm_num [f]
private lemma f1 : 0 ≤ f 1 := by norm_num [f]

example : quantilePrice (valueLaw f) (1 / 2) = 1 := by
  rw [quantilePrice_valueLaw f_concave f_cont f0 ⟨by norm_num, by norm_num⟩]; norm_num [f]

-- The upper endpoint `q = 1`: the price is `f(1)/1 = 0`.
example : quantilePrice (valueLaw f) 1 = 0 := by
  rw [quantilePrice_valueLaw f_concave f_cont f0 ⟨one_pos, le_rfl⟩]; norm_num [f]

example : revenueCurve (valueLaw f) (1 / 2) = 1 / 2 := by
  rw [revenueCurve_valueLaw_eqOn f_concave f_cont f0 ⟨by norm_num, by norm_num⟩]; norm_num [f]

example : IsRegular (valueLaw f) := isRegular_valueLaw f_concave f_cont f0

/-- The right limit at `0` is the endpoint revenue `1/4`; the raw value at `0` is `0`. -/
example : limitAtZero (revenueCurve (valueLaw f)) = 1 / 4 ∧
    revenueCurve (valueLaw f) 0 = 0 := by
  refine ⟨?_, by simp [revenueCurve]⟩
  rw [limitAtZero_revenueCurve_valueLaw f_concave f_cont f0 f1]; norm_num [f]

-- The identity on `(0, 1]` does not extend to `[0, 1]`: at `0` the raw curve is not `f(0)`.
example : ¬ EqOn (revenueCurve (valueLaw f)) f (Icc 0 1) := fun h => by
  have := h ⟨le_rfl, zero_le_one⟩
  simp [revenueCurve, f] at this
  norm_num at this

example : valueLaw f (Iio 0) = 0 := valueLaw_Iio_zero f_concave f_cont f0 f1

/-! ### Control: the endpoint condition in the support statement -/

private lemma g_cont : ContinuousOn (fun q : ℝ => 1 / 2 + (-1) * q) (Icc 0 1) := by fun_prop

/-- The selling quantile of `r(q) = 1/2 - q` at the price `0` is `1/2`. -/
private lemma sellQuantile_g : sellQuantile (fun q : ℝ => 1 / 2 + (-1) * q) 0 = 1 / 2 := by
  have hm := (sellQuantile_mem g_cont (by norm_num) 0).2
  refine le_antisymm (by linarith) (le_csSup (bddAbove_sellSet 0) ⟨⟨by norm_num, by norm_num⟩, ?_⟩)
  norm_num

/-- For `r(q) = 1/2 - q`, with `r(1) = -1/2 < 0`, the law puts probability `1/2` on negative
values, so `valueLaw_Iio_zero` cannot drop `r(1) ≥ 0`. -/
example : (valueLaw fun q : ℝ => 1 / 2 + (-1) * q).real (Iio 0) = 1 / 2 := by
  rw [valueLaw_real_Iio (affine_concave (1 / 2) (-1)) g_cont (by norm_num), sellQuantile_g]
  norm_num

example : (valueLaw fun q : ℝ => 1 / 2 + (-1) * q) (Iio 0) ≠ 0 := fun h => by
  have := valueLaw_real_Iio (affine_concave (1 / 2) (-1)) g_cont (by norm_num) 0
  rw [sellQuantile_g, measureReal_def, h] at this
  norm_num at this

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.quantilePrice_valueLaw'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quantilePrice_valueLaw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.revenueCurve_valueLaw_eqOn'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenueCurve_valueLaw_eqOn

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.isRegular_valueLaw'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isRegular_valueLaw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.limitAtZero_revenueCurve_valueLaw'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limitAtZero_revenueCurve_valueLaw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.valueLaw_Iio_zero'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms valueLaw_Iio_zero
end MathlibExtTest.GameTheory.MechanismDesign.ValueLawRevenueCurve
