/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.LinearSystemPivot

open Matrix

namespace MathlibExt.LinearAlgebra.Matrix.LinearSystemPivot

/-- The pivot matrix of the entry $a_{11} = 2$ of a $2 \times 2$ matrix. -/
example : pivotMatrix !![(2 : ℝ), 4; 1, 3] 0 0 = !![1 / 2, 0; -1 / 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pivotMatrix]

/-- After the pivot, column `s` is the unit vector of row `r`. -/
example : (pivotMatrix !![(2 : ℝ), 4; 1, 3] 0 0 * !![(2 : ℝ), 4; 1, 3]) 1 0 = 0 :=
  (pivot_preserves_solutions.2.2.1 _ ![0, 0] 0 0 (by norm_num)).2.2.2.2 1 (by decide)

/-- Scaling an equation by `0` can add solutions, so the hypothesis `α ≠ 0` is needed. -/
example : (fun _ => (2 : ℝ)) ∈
    {x : Fin 1 → ℝ |
      (scaleRow (!![(1 : ℝ)], ![1]) 0 0).1 *ᵥ x = (scaleRow (!![(1 : ℝ)], ![1]) 0 0).2} ∧
    (fun _ => (2 : ℝ)) ∉ {x : Fin 1 → ℝ | !![(1 : ℝ)] *ᵥ x = ![1]} := by
  constructor
  · funext i
    fin_cases i
    simp [scaleRow_eq_updateRow, Matrix.mulVec, dotProduct, Matrix.updateRow_apply]
  · intro h
    have := congrFun h 0
    norm_num [Matrix.mulVec, dotProduct] at this

/-- Adding `-1` times an equation to itself can add solutions, so the hypothesis `k ≠ i` is
needed. -/
example : (fun _ => (2 : ℝ)) ∈
    {x : Fin 1 → ℝ |
      (addRow (!![(1 : ℝ)], ![1]) 0 0 (-1)).1 *ᵥ x = (addRow (!![(1 : ℝ)], ![1]) 0 0 (-1)).2} ∧
    (fun _ => (2 : ℝ)) ∉ {x : Fin 1 → ℝ | !![(1 : ℝ)] *ᵥ x = ![1]} := by
  constructor
  · funext i
    fin_cases i
    simp [addRow_eq_updateRow, Matrix.mulVec, dotProduct, Matrix.updateRow_apply]
  · intro h
    have := congrFun h 0
    norm_num [Matrix.mulVec, dotProduct] at this

/-! A rectangular fixture: three equations in four unknowns, pivot on the entry $a_{11} = 2$,
with nonzero right-hand side and a nonzero objective coefficient in the pivot column. -/

/-- The coefficient matrix of the fixture. -/
private def fixA : Matrix (Fin 3) (Fin 4) ℝ := !![2, 1, 4, 0; 1, 3, 2, 1; -1, 0, 1, 2]

/-- The right-hand side of the fixture. -/
private def fixb : Fin 3 → ℝ := ![4, 5, 1]

/-- The pivot sequence in the row order `1, 2` gives the expected system. -/
example :
    [1, 2].foldl (fun S i => addRow S i 0 (-fixA i 0)) (scaleRow (fixA, fixb) 0 (fixA 0 0)⁻¹) =
    (!![1, 1 / 2, 2, 0; 0, 5 / 2, 0, 1; 0, 1 / 2, 3, 2], ![2, 3, 3]) := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      norm_num [fixA, fixb, addRow_eq_updateRow, scaleRow_eq_updateRow, Matrix.updateRow_apply]
  · fin_cases i <;> norm_num [fixA, fixb, addRow_eq_updateRow, scaleRow_eq_updateRow]

/-- The pivot sequence in the row order `2, 1` gives the same system. -/
example :
    [2, 1].foldl (fun S i => addRow S i 0 (-fixA i 0)) (scaleRow (fixA, fixb) 0 (fixA 0 0)⁻¹) =
    (!![1, 1 / 2, 2, 0; 0, 5 / 2, 0, 1; 0, 1 / 2, 3, 2], ![2, 3, 3]) := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      norm_num [fixA, fixb, addRow_eq_updateRow, scaleRow_eq_updateRow, Matrix.updateRow_apply]
  · fin_cases i <;> norm_num [fixA, fixb, addRow_eq_updateRow, scaleRow_eq_updateRow]

/-- Multiplication by the pivot matrix gives the same system. -/
example : (pivotMatrix fixA 0 0 * fixA, pivotMatrix fixA 0 0 *ᵥ fixb) =
    (!![1, 1 / 2, 2, 0; 0, 5 / 2, 0, 1; 0, 1 / 2, 3, 2], ![2, 3, 3]) := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      norm_num [fixA, pivotMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [fixA, fixb, pivotMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- With the objective $5 + 3x_1 + x_2 - x_3 + 2x_4$, the pivot turns the objective coefficients
into $(0, -1/2, -7, 2)$ and the constant into $11$. -/
example :
    (fun j => (pivotMatrix (objectiveSystem fixA fixb ![3, 1, -1, 2] 5).1 (some 0) (some 0) *
      (objectiveSystem fixA fixb ![3, 1, -1, 2] 5).1) none (some j)) = ![0, -1 / 2, -7, 2] ∧
    -(pivotMatrix (objectiveSystem fixA fixb ![3, 1, -1, 2] 5).1 (some 0) (some 0) *ᵥ
      (objectiveSystem fixA fixb ![3, 1, -1, 2] 5).2) none = 11 := by
  constructor
  · funext j
    fin_cases j <;> norm_num [fixA, pivotMatrix, objectiveSystem, Matrix.mul_apply,
      Fintype.sum_option, Fin.sum_univ_three]
  · norm_num [fixA, fixb, pivotMatrix, objectiveSystem, Matrix.mulVec, dotProduct,
      Fintype.sum_option, Fin.sum_univ_three]

/-- The pivoted objective agrees with the original one at a feasible point. -/
example (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ) (c : Fin 3 → ℝ) (c₀ : ℝ)
    (h : A 1 2 ≠ 0) (x : Fin 3 → ℝ) (hx : A *ᵥ x = b) (hx0 : 0 ≤ x) :
    -(pivotMatrix (objectiveSystem A b c c₀).1 (some 1) (some 2) *ᵥ
        (objectiveSystem A b c c₀).2) none +
      (fun j => (pivotMatrix (objectiveSystem A b c c₀).1 (some 1) (some 2) *
        (objectiveSystem A b c c₀).1) none (some j)) ⬝ᵥ x = c₀ + c ⬝ᵥ x :=
  (pivot_preserves_solutions.2.2.2 A b c c₀ 1 2 h).2.2.2.2.2 x hx hx0

end MathlibExt.LinearAlgebra.Matrix.LinearSystemPivot
