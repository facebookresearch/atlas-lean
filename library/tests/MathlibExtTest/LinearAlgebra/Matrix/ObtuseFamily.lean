/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ObtuseFamily
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for obtuse families of vectors

* `c₀ = (1, 0)` and `c₁ = (-1, 1)` have dot product `-1 ≤ 0`, and `w = (1, 2)` has `w ⬝ c₀ = 1` and
  `w ⬝ c₁ = 1`: `w = 3 c₀ + 2 c₁` has positive coefficients.
* `(1, 0)` and `(0, 1)` have dot product `0 ≤ 0`, and `(1, -1) = 1 (1, 0) - 1 (0, 1)` has a
  negative coefficient: `(1, -1) ⬝ (0, 1) = -1`, so the common positive direction is needed.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.ObtuseFamily

-- The family `c₀ = (1, 0)`, `c₁ = (-1, 1)`.
private def fam : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![-1, 1]]

private theorem fam_obtuse : ∀ i j, i ≠ j → fam i ⬝ᵥ fam j ≤ 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [fam, dotProduct, Fin.sum_univ_two]

private theorem fam_pos : ∀ i, 0 < ![(1 : ℝ), 2] ⬝ᵥ fam i := by
  intro i
  fin_cases i <;> norm_num [fam, dotProduct, Fin.sum_univ_two]

/-- `(1, 2) = 3 (1, 0) + 2 (-1, 1)`, and both coefficients are positive. -/
example : ∀ i, 0 < ![(3 : ℝ), 2] i := by
  refine pos_of_sum_smul_eq_of_dotProduct_nonpos fam_obtuse fam_pos ?_
  funext v
  fin_cases v <;> norm_num [fam, Fin.sum_univ_two]

/-- Without a common positive direction a coefficient can be negative: `(1, 0)` and `(0, 1)` are
obtuse, `(1, -1) = 1 (1, 0) - 1 (0, 1)`, and `(1, -1) ⬝ (0, 1) = -1`. -/
example : ((![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![0, 1]) ≤ 0 ∧
    (1 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (-1 : ℝ) • ![0, 1] = ![1, -1] ∧
    ((![1, -1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1]) < 0 := by
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], ?_,
    by norm_num [dotProduct, Fin.sum_univ_two]⟩
  funext v
  fin_cases v <;> norm_num

end MathlibExtTest.LinearAlgebra.Matrix.ObtuseFamily
