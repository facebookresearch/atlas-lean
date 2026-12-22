/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BorderedCopiesNilpotency
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Boundary and sharpness tests for the bordered copies of a nilpotent matrix -/

namespace BorderedCopiesTest

private def nFour : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 0, 0;
  1, 0, 0, -1; 0, 1, 0, 0]

-- The (0,0) entry is zero, but the first row and first column have separate witnesses.
private lemma nFour_index : nilpotencyClass nFour = 2 := by
  refine nilpotencyClass_eq_succ_iff.mpr ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [nFour, pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  · intro e
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 1) e
    norm_num [nFour] at h

-- With three copies of a scalar zero, the return couplings are -2, 1, 1, not three ones.
private abbrev S := Matrix.bvtBorderedCopies 3 (0 : Matrix (Fin 1) (Fin 1) ℝ)

example : S none (some (0, 0)) = 1 ∧ S (some (0, 0)) none = -2 ∧
    S (some (2, 0)) none = 1 ∧ S (some (0, 0)) (some (1, 0)) = 0 := by
  norm_num [S, Matrix.bvtBorderedCopies]

example : (S ^ 2) (some (0, 0)) (some (2, 0)) = -2 ∧ (S ^ 2) none none = 0 := by
  norm_num [S, pow_two, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type,
    Fin.sum_univ_three, Matrix.bvtBorderedCopies]

example : nilpotencyClass S = 3 := by
  obtain ⟨_, _, h⟩ := Matrix.bvtBorderedCopies_nilpotency_index
    (by norm_num : 2 ≤ 3) (0 : Matrix (Fin 1) (Fin 1) ℝ) IsNilpotent.zero
  simpa [S] using h ⟨0, by simp⟩ ⟨0, by simp⟩

example : nFour 0 0 = 0 ∧ nilpotencyClass (Matrix.bvtBorderedCopies 3 nFour) = 5 := by
  have hn : IsNilpotent nFour := pos_nilpotencyClass_iff.mp (by rw [nFour_index]; norm_num)
  obtain ⟨_, _, h⟩ := Matrix.bvtBorderedCopies_nilpotency_index (by norm_num : 2 ≤ 3) nFour hn
  rw [nFour_index] at h
  exact ⟨rfl, h ⟨1, by norm_num [nFour]⟩ ⟨2, by norm_num [nFour]⟩⟩

private def low : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

example : (Matrix.bvtBorderedCopies 2 low) ^ 4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.bvtBorderedCopies, low]

end BorderedCopiesTest
