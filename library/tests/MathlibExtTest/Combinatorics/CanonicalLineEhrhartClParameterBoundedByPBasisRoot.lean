/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CanonicalLineEhrhartClParameterBoundedByPBasisRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the SNN CL-polynomial parameter bound

Concrete polynomials of degrees two and three exercise the even and odd factorizations.
The cubic has parameter `2`, which exceeds the degree-two bound.

## References

* Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
  INTEGERS 25 (2025), Article A68, Theorem 7 (restatement of Theorem 4).
-/

namespace MathlibExtTest.Combinatorics.CanonicalLineEhrhartClParameterBoundedByPBasisRoot

open Polynomial MetaMathlibExt

private theorem quadratic_snn : IsSNN (X ^ 2 + X + C (1 / 2 : ℂ)) := by
  have hd : (X ^ 2 + X + C (1 / 2 : ℂ)).natDegree = 2 := by compute_degree!
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, natDegree_zero] at hd
    norm_num at hd
  · intro i hi
    rw [hd] at hi
    interval_cases i <;> norm_num [hStarCoeff, hd, Finset.sum_range_succ, Nat.choose]

example : ∃ β : ℝ,
    (pBasis 2 0).IsRoot (-(1 / 2 : ℝ) + (β : ℂ) * Complex.I) ∧
      (1 / 2 : ℝ) ≤ 1 / 4 + β ^ 2 := by
  have hd : (X ^ 2 + X + C (1 / 2 : ℂ)).natDegree = 2 := by compute_degree!
  have hcl : IsCLWithParameters (X ^ 2 + X + C (1 / 2 : ℂ)) 1 [1 / 2] := by
    norm_num [IsCLWithParameters, clQuadraticProduct, hd, Nat.even_iff]
  exact cl_parameter_bounded_by_pBasis_root _ 1 [1 / 2] 2 hd hcl quadratic_snn
    (1 / 2) (by simp)

private theorem cubic_snn : IsSNN ((2 * X + 1) * (X ^ 2 + X + C (2 : ℂ))) := by
  have hd : ((2 * X + 1) * (X ^ 2 + X + C (2 : ℂ))).natDegree = 3 := by compute_degree!
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, natDegree_zero] at hd
    norm_num at hd
  · intro i hi
    rw [hd] at hi
    interval_cases i <;> norm_num [hStarCoeff, hd, Finset.sum_range_succ, Nat.choose]

example : ∃ β : ℝ,
    (pBasis 3 0).IsRoot (-(1 / 2 : ℝ) + (β : ℂ) * Complex.I) ∧
      (2 : ℝ) ≤ 1 / 4 + β ^ 2 := by
  have hd : ((2 * X + 1) * (X ^ 2 + X + C (2 : ℂ))).natDegree = 3 := by compute_degree!
  have hcl : IsCLWithParameters ((2 * X + 1) * (X ^ 2 + X + C (2 : ℂ))) 1 [2] := by
    norm_num [IsCLWithParameters, clQuadraticProduct, hd, Nat.even_iff]
  exact cl_parameter_bounded_by_pBasis_root _ 1 [2] 3 hd hcl cubic_snn 2 (by simp)

end MathlibExtTest.Combinatorics.CanonicalLineEhrhartClParameterBoundedByPBasisRoot
