/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.StrictlyUltrametricInverse
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.StrictlyUltrametricInverse

-- Two leaves meet at height two, a third joins at height one, and the fourth is disconnected.
private def tree : Matrix (Fin 4) (Fin 4) ℝ :=
  !![4, 2, 1, 0; 2, 3, 1, 0; 1, 1, 2, 0; 0, 0, 0, 5]

private lemma tree_ultrametric : tree.IsStrictlyUltrametric := by
  constructor
  · apply IsSymm.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [tree]
  · intro i; fin_cases i <;> norm_num [tree]
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [tree] at *
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [tree]

example : tree.PosDef ∧ tree⁻¹.IsZMatrix ∧ ∀ i, 0 < ∑ j, tree⁻¹ i j := by
  obtain ⟨p, _, z, r, _⟩ := tree_ultrametric.posDef_inverse_stieltjes
  exact ⟨p, z, r⟩

-- Positive definiteness and strict row diagonal dominance do not replace the three-index
-- hypothesis: the inverse of this tridiagonal matrix has a positive corner entry.
private def path : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 1, 3, 1; 0, 1, 2]

example : path.PosDef ∧ ¬ path.IsStrictlyUltrametric ∧ 0 < path⁻¹ 0 2 := by
  refine ⟨?_, ?_, ?_⟩
  · apply PosDef.of_dotProduct_mulVec_pos
    · apply isHermitian_iff_isSymm.mpr; apply IsSymm.ext; intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro x hx
      have pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        have h := (PosDef.one : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef).dotProduct_mulVec_pos hx
        simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using h
      simp [path, dotProduct, mulVec, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2)]
  · intro h; have bad := h.min_le 0 2 1; norm_num [path] at bad
  · let Q : Matrix (Fin 3) (Fin 3) ℝ := (1/8 : ℝ) • !![5, -2, 1; -2, 4, -2; 1, -2, 5]
    have eq : path * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [path, Q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
    rw [inv_eq_right_inv eq]; norm_num [Q]

end MathlibExtTest.LinearAlgebra.Matrix.StrictlyUltrametricInverse
