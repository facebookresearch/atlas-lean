/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.CoppersmithWinogradBorderRank
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the Coppersmith–Winograd border rank theorem
-/

set_option autoImplicit false

namespace Cslib.CoppersmithWinogradBorderRankWanted

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

example :
    HasTensorBorderRankAtMost (coppersmithWinogradTensor (ZMod 2) 2 (by decide)) 4 ∧
    ¬ HasTensorBorderRankAtMost (coppersmithWinogradTensor (ZMod 2) 2 (by decide)) 3 ∧
    IsConcise (coppersmithWinogradTensor (ZMod 2) 2 (by decide)) := by
  obtain ⟨upper, lower, _, concise⟩ := coppersmith_winograd_border_rank (ZMod 2) 2 (by decide)
  exact ⟨upper, lower, concise⟩

private def diagonal (a b c : Fin 3) : ℚ :=
  if a = b ∧ b = c then 1 else 0

example :
    ¬ HasTensorBorderRankAtMost ((trilinearTensorCoefficients ℚ (Fin 3) (Fin 3) (Fin 3)).symm
      diagonal) 2 := by
  have rankOfDiagonalColumns (M : Matrix (Fin 3) (Fin 3 × Fin 3) ℚ)
      (hM : ∀ a i, M a (i, i) = if a = i then 1 else 0) : M.rank = 3 := by
    have h : M.submatrix id (fun i => (i, i)) = (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
      apply Matrix.ext
      intro a i
      rw [Matrix.one_apply]
      exact hM a i
    have lower := Matrix.rank_submatrix_le M id (fun i => (i, i))
    rw [h, Matrix.rank_one, Fintype.card_fin] at lower
    exact le_antisymm (by simpa using Matrix.rank_le_card_height M) lower
  apply (coppersmith_winograd_border_rank ℚ 1 (by decide)).2.2.1
  simp only [IsConcise, LinearEquiv.apply_symm_apply]
  refine ⟨rankOfDiagonalColumns _ ?_, rankOfDiagonalColumns _ ?_, rankOfDiagonalColumns _ ?_⟩
  · intro a i
    change diagonal a i i = _
    simp [diagonal]
  · intro a i
    change diagonal i a i = _
    by_cases h : a = i <;> simp [diagonal, h]
  · intro a i
    change diagonal i i a = _
    simp [diagonal, eq_comm (a := i) (b := a)]

end Cslib.CoppersmithWinogradBorderRankWanted
