/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.TalvilaL2Quadrature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TalvilaL2QuadratureTest
open CorrectedTrapezoid Polynomial Finset Real

-- At order one this is exactly the trapezoidal rule.
example (a b : ℝ) (F : ℕ → ℝ → ℝ) : endpointRule 1 a b F =
    (b - a) / 2 * (F 0 a + F 0 b) := by
  norm_num [endpointRule, sum_range_succ]; left; ring

-- At order two the endpoint slopes occur with opposite signs. No symmetry of [a,b] is needed.
example (a b : ℝ) (F : ℕ → ℝ → ℝ) : endpointRule 2 a b F =
    (b - a) / 2 * (F 0 a + F 0 b) + (b - a) ^ 2 / 12 * (F 1 a - F 1 b) := by
  norm_num [endpointRule, sum_range_succ, Nat.choose]; ring

-- On [1,3] the quartic A=(X−1)²(X−3)²/24 has zero endpoint values and slopes,
-- but attains a nonzero error with the sharp constant 2!·2^(5/2)/(4!√5).
example : let A := endpointExtremizer 2 1 3
    let F := fun j : ℕ ↦ (derivative^[j] A).eval
    let L := sqrt (∫ x in (1 : ℝ)..3, (F 2 x) ^ 2)
    endpointRule 2 1 3 F = 0 ∧ 0 < L ∧
      |∫ x in (1 : ℝ)..3, F 0 x| = sqrt 2 / (3 * sqrt 5) * L := by
  obtain ⟨z, pos, eq⟩ := endpointRule_attained 2 1 3 (by norm_num)
  refine ⟨z, pos, ?_⟩
  rw [z, sub_zero] at eq
  norm_num at eq ⊢
  convert eq using 1; ring

-- Check the signed error of that same quartic independently by an antiderivative.
example : (∫ x in (1 : ℝ)..3, (endpointExtremizer 2 1 3).eval x) = 2 / 45 := by
  let Y : ℝ[X] := X - 1
  let H : ℝ[X] := C (1 / 120) * Y ^ 5 - C (1 / 24) * Y ^ 4 + C (1 / 18) * Y ^ 3
  have h (x : ℝ) : HasDerivAt H.eval ((endpointExtremizer 2 1 3).eval x) x := by
    convert H.hasDerivAt x using 1
    norm_num [H, Y, endpointExtremizer, derivative_mul, derivative_pow]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h x)
    ((endpointExtremizer 2 1 3).differentiable.continuous.intervalIntegrable ..)]
  norm_num [H, Y]

end TalvilaL2QuadratureTest
