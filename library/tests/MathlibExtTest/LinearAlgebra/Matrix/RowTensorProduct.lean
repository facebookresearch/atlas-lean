/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RowTensorProduct
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

open Matrix
open scoped Kronecker

namespace RowTensorProductTest

private def left : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, -5]
private def right : Matrix (Fin 2) (Fin 3) ℝ := !![2, 3, 5; 7, 11, 13]

example :
    (rowTensorProduct (fun _ : Fin 1 ↦ left)).submatrix id
      (Equiv.piUnique fun _ : Fin 1 ↦ Fin 2).symm = left :=
  rowTensorProduct_unique _

private def widths : Fin 2 → ℕ := ![2, 3]

private def factors : (j : Fin 2) → Matrix (Fin 2) (Fin (widths j)) ℝ :=
  Fin.cons left (Fin.cons right finZeroElim)

example : rowTensorProduct factors =
    (left ⊗ₖ right).submatrix (fun i ↦ (i, i)) (piFinTwoEquiv fun j ↦ Fin (widths j)) :=
  rowTensorProduct_fin_two_eq_kronecker factors

example : rowTensorProduct factors =
    (leftᵀ.khatriRao rightᵀ)ᵀ.submatrix id (piFinTwoEquiv fun j ↦ Fin (widths j)) :=
  rowTensorProduct_fin_two_eq_khatriRao factors

-- The second column of each factor gives column five of the six-column product.
example :
    let e := (piFinTwoEquiv fun j ↦ Fin (widths j)).trans finProdFinEquiv
    let u := (piFinTwoEquiv fun j ↦ Fin (widths j)).symm ((1 : Fin 2), (1 : Fin 3))
    (e u).val + 1 = 5 ∧ (rowTensorProduct factors).submatrix id e.symm 1 (e u) = -55 := by
  intro e u
  obtain ⟨_, hpos, hentry⟩ := rowTensorProduct_fin_two_lex factors 1 u
  refine ⟨hpos.trans ?_, hentry.trans ?_⟩
  · rfl
  · change (-5 : ℝ) * 11 = -55
    norm_num

-- The last column in the first group precedes the first column in the next group.
example :
    let p := piFinTwoEquiv fun j ↦ Fin (widths j)
    let e := p.trans finProdFinEquiv
    e (p.symm ((0 : Fin 2), (2 : Fin 3))) < e (p.symm ((1 : Fin 2), (0 : Fin 3))) := by
  intro p e
  apply ((rowTensorProduct_fin_two_lex factors 0 _).1 _).mpr
  decide

example :
    rowTensorProduct ![left, left, left] 1 ![0, 1, 0] = -45 := by
  rw [rowTensorProduct_apply, Fin.prod_univ_three]
  change (3 : ℝ) * -5 * 3 = -45
  norm_num

end RowTensorProductTest
