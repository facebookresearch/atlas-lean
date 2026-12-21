/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.QProcess
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A transient block with unequal left and right Perron vectors -/

open Matrix ProbabilityTheory ProbabilityTheory.QProcess

namespace QProcessTest

private noncomputable def core : Matrix (Fin 2) (Fin 2) ℝ := !![1/3, 1/2; 1/12, 1/4]
private noncomputable def w : Fin 2 → ℝ := ![1/3, 2/3]
private noncomputable def z : Fin 2 → ℝ := ![9/5, 3/5]

-- Neither the unweighted transpose nor a transform of the untransposed core has these entries.
example : kernel core (1/2) w = !![2/3, 1/3; 1/2, 1/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [kernel, core, w]

example : kernel core (1/2) w ∈ rowStochastic ℝ (Fin 2) ∧
    (∀ i, 0 < (w * z) i) ∧ ∑ i, (w * z) i = 1 ∧ (w * z) ᵥ* kernel core (1/2) w = w * z := by
  apply stationary
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [core]
  · norm_num
  · intro i; fin_cases i <;> norm_num [w]
  · intro i; fin_cases i <;> norm_num [z]
  · ext i; fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_two, core, w]
  · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, core, z]
  · norm_num [dotProduct, Fin.sum_univ_two, w, z]

example : IsDetailedBalance (w * z) (kernel core (1/2) w) := by
  apply (detailedBalance_iff (by norm_num) (by intro i; fin_cases i <;> norm_num [w])).mpr
  rw [IsSymm.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [mul_diagonal, diagonal_mul, w, z, core]

-- At time one the column is sampled at time two, before normalization.
example : rescaledLaw (1/2) w (fun s => ![s, 1]) 1 0 = 1/2 := by
  norm_num [rescaledLaw, w, dotProduct, Fin.sum_univ_two]

example : rescaledLaw (1/2) w (fun _ => 0) 1 = 0 := by
  simp [rescaledLaw]

end QProcessTest
