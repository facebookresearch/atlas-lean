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
      (addRow (!![(1 : ℝ)], ![1]) 0 0 (-1)).1 *ᵥ x = (addRow (!![(1 : ℝ)], ![1]) 0 0 (-1)).2} := by
  funext i
  fin_cases i
  simp [addRow_eq_updateRow, Matrix.mulVec, dotProduct, Matrix.updateRow_apply]

/-- The pivoted objective agrees with the original one at a feasible point. -/
example (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ) (c : Fin 3 → ℝ) (c₀ : ℝ)
    (h : A 1 2 ≠ 0) (x : Fin 3 → ℝ) (hx : A *ᵥ x = b) (hx0 : 0 ≤ x) :
    -(pivotMatrix (objectiveSystem A b c c₀).1 (some 1) (some 2) *ᵥ
        (objectiveSystem A b c c₀).2) none +
      (fun j => (pivotMatrix (objectiveSystem A b c c₀).1 (some 1) (some 2) *
        (objectiveSystem A b c c₀).1) none (some j)) ⬝ᵥ x = c₀ + c ⬝ᵥ x :=
  (pivot_preserves_solutions.2.2.2 A b c c₀ 1 2 h).2.2.2.2.2 x hx hx0

end MathlibExt.LinearAlgebra.Matrix.LinearSystemPivot
