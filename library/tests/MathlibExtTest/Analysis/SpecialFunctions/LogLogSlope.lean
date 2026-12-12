/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.LogLogSlope

/-!
# Tests for slopes on log–log axes and kernel smoothing in log space

Each definition is evaluated by unfolding it, on functions and data chosen so that common
mistakes give different values:

* `logLogSlope` of the power law `3 * t ^ 2` at `5` is `2`; of `t + 1` at `2` it is `2 / 3`
  (the plain derivative would give `1`, the derivative of `log f` would give `1 / 3`); of `-t`
  at `2` it is `1`, because `Real.log` takes absolute values.
* `logKernelSmooth` with the kernel `2 + u`, positions `1` and `e` and values `3` and `6` at `1`
  is `4` (the unweighted mean is `9 / 2`, and the reversed difference `log x - log s` gives
  `24 / 5`); at `e` it is `21 / 5`, so it depends on `log s`; with a kernel that vanishes
  everywhere it is `0`.
-/

@[expose] public section

namespace MetaMathlibExtTest.LogLogSlope

open MetaMathlibExt

/-- **Positions for the smoothing tests.** The two positions `1` and `e = Real.exp 1`, whose
logarithms are `0` and `1`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space). -/
noncomputable def testPositions : Fin 2 → ℝ := ![1, Real.exp 1]

/-- **Values for the smoothing tests.** The values `3` and `6` at the two positions.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space). -/
def testValues : Fin 2 → ℝ := ![3, 6]

/-- The power law `3 * t ^ 2` has log–log slope `2` at `5`, computed from the definition. -/
example : logLogSlope (fun t => 3 * t ^ 2) 5 = 2 := by
  unfold logLogSlope
  have h : (fun u => Real.log (3 * Real.exp u ^ 2)) = fun u => Real.log 3 + 2 * u := by
    funext u
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [h, (((hasDerivAt_id' _).const_mul (2 : ℝ)).const_add (Real.log 3)).deriv]
  ring

/-- The power law `3 * t ^ 2` does not have log–log slope `3` at `5`. -/
example : logLogSlope (fun t => 3 * t ^ 2) 5 ≠ 3 := by
  unfold logLogSlope
  have h : (fun u => Real.log (3 * Real.exp u ^ 2)) = fun u => Real.log 3 + 2 * u := by
    funext u
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [h, (((hasDerivAt_id' _).const_mul (2 : ℝ)).const_add (Real.log 3)).deriv]
  norm_num

/-- The function `t + 1` has log–log slope `2 / 3` at `2`, not its derivative `1` nor the
derivative `1 / 3` of `log (t + 1)`. -/
example : logLogSlope (fun t => t + 1) 2 = 2 / 3 := by
  unfold logLogSlope
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hd := ((Real.hasDerivAt_exp (Real.log 2)).add_const 1).log (by rw [h2]; norm_num)
  rw [hd.deriv, h2]
  norm_num

/-- Lean's `Real.log` takes absolute values, so `-t` has log–log slope `1` at `2`. -/
example : logLogSlope (fun t => -t) 2 = 1 := by
  unfold logLogSlope
  have h : (fun u => Real.log (-Real.exp u)) = fun u => u := by
    funext u
    rw [Real.log_neg_eq_log, Real.log_exp]
  rw [h, deriv_id'']

/-- Smoothing with the kernel `2 + u`: weights `2` at position `1` and `1` at position `e`, so the
smoothed value at `1` is `(2 * 3 + 1 * 6) / 3 = 4`. -/
example : logKernelSmooth (fun u => 2 + u) Finset.univ testPositions testValues 1 = 4 := by
  simp [logKernelSmooth, testPositions, testValues, Fin.sum_univ_two]
  norm_num

/-- The smoothed value is not the unweighted mean `9 / 2`. -/
example : logKernelSmooth (fun u => 2 + u) Finset.univ testPositions testValues 1 ≠ 9 / 2 := by
  simp [logKernelSmooth, testPositions, testValues, Fin.sum_univ_two]
  norm_num

/-- The kernel is applied to `log s - log x`, not `log x - log s`, which would give `24 / 5`. -/
example : logKernelSmooth (fun u => 2 + u) Finset.univ testPositions testValues 1 ≠ 24 / 5 := by
  simp [logKernelSmooth, testPositions, testValues, Fin.sum_univ_two]
  norm_num

/-- With total weight `0` the smoothed value is Lean's `0`. -/
example : logKernelSmooth (fun _ => 0) Finset.univ testPositions testValues 5 = 0 := by
  simp [logKernelSmooth]

/-- At `e` the weights are `3` at position `1` and `2` at position `e`, so the smoothed value is
`(3 * 3 + 2 * 6) / 5 = 21 / 5`; a kernel that ignored `log s` would give `4` again. -/
example : logKernelSmooth (fun u => 2 + u) Finset.univ testPositions testValues (Real.exp 1) =
    21 / 5 := by
  simp [logKernelSmooth, testPositions, testValues, Fin.sum_univ_two]
  norm_num

end MetaMathlibExtTest.LogLogSlope
