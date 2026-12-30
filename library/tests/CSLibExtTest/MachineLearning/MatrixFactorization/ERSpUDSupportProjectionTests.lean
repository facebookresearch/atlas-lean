/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MatrixFactorization.ERSpUDSupportProjection
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NormNum

/-!
# ER-SpUD support projection tests

The constraint vector selects the first row. The two cases have one selected column
and no selected columns, respectively.
-/

namespace Cslib.MachineLearning.MatrixFactorization.ERSpUD

open Finset Matrix

-- The two rows cancel in the first column, where the remainder has absolute value one.
example :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 2]
    (∑ j, |(![1, 1] ᵥ* X) j|) ≥ 1 + 3 - 2 * 1 := by
  intro X
  refine le_of_eq_of_le ?_ (support_projection_bound (by decide) (by decide) X ![1, 0]
    ![1, 1] (by simp [dotProduct, Fin.sum_univ_two]))
  norm_num [X, sum_filter, Fin.sum_univ_two, Fin.exists_fin_two, vecMul_apply_eq_sum,
    vecHead, vecTail, Set.indicator_apply, Function.mem_support]

-- The selected row vanishes, so the restricted sum is empty even though the other row is nonzero.
example :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; -2, 3]
    (∑ j, |(![1, 1] ᵥ* X) j|) ≥ 0 + 5 - 2 * 0 := by
  intro X
  refine le_of_eq_of_le ?_ (support_projection_bound (by decide) (by decide) X ![1, 0]
    ![1, 1] (by simp [dotProduct, Fin.sum_univ_two]))
  norm_num [X, sum_filter, Fin.sum_univ_two, Fin.exists_fin_two, vecMul_apply_eq_sum,
    vecHead, vecTail, Set.indicator_apply, Function.mem_support]

end Cslib.MachineLearning.MatrixFactorization.ERSpUD
