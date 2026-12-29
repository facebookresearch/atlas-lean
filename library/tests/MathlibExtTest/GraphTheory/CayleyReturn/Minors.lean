/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Minors
import Mathlib.Tactic.NormNum

open MathlibExt.GraphTheory.CayleyReturn

-- A row difference may have negative weights. The estimate also works for a single point.
example (F : Matrix (Fin 1) (Fin 1) ℝ) (h : |F 0 0| ≤ 3) :
    |((Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ)) * F).det| * 1 ≤ 3 := by
  apply det_average_le _ _ (by decide) (by intros; norm_num) (by norm_num)
  · intro x
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, id_eq, Subsingleton.elim (x 0) 0]
    exact h
  · norm_num
