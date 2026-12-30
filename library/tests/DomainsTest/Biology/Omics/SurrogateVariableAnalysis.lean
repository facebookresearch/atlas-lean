/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SurrogateVariableAnalysis
import Mathlib.Tactic.NormNum

open Matrix Domains.Biology.Omics.SurrogateVariableAnalysis

namespace DomainsTest.Biology.Omics.SurrogateVariableAnalysis

/-! ### Residuals and permutations

With an empty design (`p = 0`) nothing is fitted, and the residual matrix is the expression
matrix itself. Identity permutations leave a matrix unchanged. -/

example (x : Matrix (Fin 2) (Fin 3) ℝ) : residuals (0 : Matrix (Fin 3) (Fin 0) ℝ) x = x := by
  ext i j
  simp [residuals, MathlibExt.Probability.Statistics.LinearModel.residualMatrix]

example (A : Matrix (Fin 2) (Fin 3) ℝ) : permuteRows A (fun _ => 1) = A := by
  ext i j
  simp [permuteRows]

/-! ### Number of kept genes

An estimated null proportion of one keeps no gene, of zero keeps every gene, and of one half
keeps `⌊m / 2⌋` genes. -/

example : numKept 5 1 = 0 := by
  simp [numKept]

example : numKept 5 0 = 5 := by
  simp [numKept]

example : numKept 5 (1 / 2) = 2 := by
  have h : ⌊(1 - 1 / 2 : ℝ) * ((5 : ℕ) : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [numKept, h]
  rfl

end DomainsTest.Biology.Omics.SurrogateVariableAnalysis
