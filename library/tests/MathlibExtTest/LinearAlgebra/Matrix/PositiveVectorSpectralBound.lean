/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PositiveVectorSpectralBound
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Positive test vectors for nonnegative matrices -/

open Matrix
open scoped NNReal ENNReal

-- The largest unweighted row sum is five. The positive vector (3,1) gives the sharp bound 3
-- on this reducible matrix, with no requirement that the test vector be an eigenvector.
example : spectralRadius ℂ ((!![1, 4; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))
    ≤ (3 : ℝ≥0∞) := by
  apply spectralRadius_le_of_mulVec_le_smul (v := ![3, 1]) (β := 3)
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply]

-- Beta zero is allowed even with a strictly positive test vector.
example {n : Type*} [Fintype n] [Nonempty n] :
    spectralRadius ℂ ((0 : Matrix n n ℝ).map (algebraMap ℝ ℂ)) ≤ 0 := by
  apply spectralRadius_le_of_mulVec_le_smul (v := fun _ ↦ 1) (β := 0) <;> simp
