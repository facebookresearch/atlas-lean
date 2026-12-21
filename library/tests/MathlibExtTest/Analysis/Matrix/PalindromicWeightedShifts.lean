/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.PalindromicWeightedShifts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Symmetric bases for weighted shifts

The tests use both the nonzero-weight theorem and the two-weight criterion that also permits
zero weights. The complex example tests the moduli rather than equality of the weights.
-/

namespace Matrix.PalindromicShift.Examples

private abbrev symmetricBasis {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :=
  ∃ U : unitaryGroup (Fin k) ℂ, (U.valᴴ * A * U.val).IsSymm

example : symmetricBasis (shift ![1, 2, 1]) := by
  apply (exists_symmetric_basis_iff _ (by intro i; fin_cases i <;> norm_num)).mpr
  intro i; fin_cases i <;> rfl

private def phased : Fin 3 → ℂ := ![Complex.I, 2, -1]

example : symmetricBasis (shift phased) ∧ phased 0 ≠ phased 2 := by
  refine ⟨(exists_symmetric_basis_iff _ (by intro i; fin_cases i <;> norm_num [phased])).mpr ?_, ?_⟩
  · intro i; fin_cases i
    · change ‖Complex.I‖ = ‖(-1 : ℂ)‖; simp
    · rfl
    · change ‖(-1 : ℂ)‖ = ‖Complex.I‖; simp
  · intro eq; have h := congrArg Complex.im eq; norm_num [phased] at h

-- Test the symmetric-basis criterion directly, without using a trace-word obstruction.
example : ¬symmetricBasis (shift ![1, 2]) := by
  intro h; have e := (two_weights_iff 1 2).mp h; norm_num at e

example : symmetricBasis (!![0, 1, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) := by
  have e : shift ![1, 0] = !![0, 1, 0; 0, 0, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← e]; exact (two_weights_iff _ _).mpr (Or.inl (mul_zero _))

-- Matching endpoints alone is insufficient when there are more than three weights.
private def middle : Fin 4 → ℂ := ![1, 2, 3, 1]

example : ¬symmetricBasis (shift middle) := by
  intro h
  have nz (i : Fin 4) : middle i ≠ 0 := by fin_cases i <;> norm_num [middle]
  have pal := (exists_symmetric_basis_iff middle nz).mp h
  have e := pal 1; change ‖(2 : ℂ)‖ = ‖(3 : ℂ)‖ at e; norm_num at e

end Matrix.PalindromicShift.Examples
