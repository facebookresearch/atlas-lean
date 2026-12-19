/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Numerical.WeightedOrthogonalPolynomial

open MeasureTheory MetaMathlibExt Polynomial Set

namespace MathlibExtTest.Analysis.Numerical.WeightedOrthogonalPolynomial

noncomputable section

private def legendreWeight : QuadratureWeight (-1) 1 := QuadratureWeight.one (by norm_num)

private theorem legendreWeight_weightedIntegral (f : ℝ → ℝ) :
    legendreWeight.weightedIntegral f = ∫ x in (-1 : ℝ)..1, f x := by
  rw [legendreWeight.weightedIntegral_eq_setIntegral f (fun _ ↦ 1) (fun _ ↦ rfl),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  simp

/-- The Legendre polynomial `P₂ = (3 X ^ 2 - 1) / 2` is orthogonal to the polynomials of degree at
most `1` for the weight `1` on `(-1, 1)`. -/
example : legendreWeight.IsOrthogonalUpTo (C (1 / 2) * (3 * X ^ 2 - 1)) 1 := by
  rw [QuadratureWeight.isOrthogonalUpTo_iff]
  intro k hk
  rw [legendreWeight_weightedIntegral]
  interval_cases k
  · simp only [pow_zero, one_mul, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_ofNat,
      eval_one]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  · simp only [pow_one, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_ofNat, eval_one]
    have : (fun x : ℝ ↦ x * (1 / 2 * (3 * x ^ 2 - 1))) =
        fun x ↦ 3 / 2 * x ^ 3 - 1 / 2 * x := by
      funext x
      ring
    rw [this, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_id]
    norm_num

/-- `P₂` is not orthogonal to the polynomials of degree at most `2`: its integral against
`X ^ 2` is `4 / 15`. -/
example : ¬ legendreWeight.IsOrthogonalUpTo (C (1 / 2) * (3 * X ^ 2 - 1)) 2 := by
  rw [QuadratureWeight.isOrthogonalUpTo_iff]
  intro h
  have h2 := h 2 le_rfl
  rw [legendreWeight_weightedIntegral] at h2
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_ofNat, eval_one] at h2
  have : (fun x : ℝ ↦ x ^ 2 * (1 / 2 * (3 * x ^ 2 - 1))) =
      fun x ↦ 3 / 2 * x ^ 4 - 1 / 2 * x ^ 2 := by
    funext x
    ring
  rw [this, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow] at h2
  norm_num at h2

/-- The zero polynomial is orthogonal to the polynomials of every degree. -/
example (n : ℕ) : legendreWeight.IsOrthogonalUpTo 0 n := by
  intro p _
  simp [QuadratureWeight.weightedIntegral]

/-- For every weight and every `n`, a monic orthogonal polynomial of degree `n + 1` exists. -/
example {a b : ℝ} (W : QuadratureWeight a b) (n : ℕ) :
    ∃ q : ℝ[X], q ≠ 0 ∧ q.natDegree = n + 1 ∧ W.IsOrthogonalUpTo q n := by
  obtain ⟨q, hq, hdeg, horth⟩ := W.exists_monic_isOrthogonalUpTo n
  exact ⟨q, hq.ne_zero, hdeg, horth⟩

end

end MathlibExtTest.Analysis.Numerical.WeightedOrthogonalPolynomial
