/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedMullerErasure
import Mathlib.Algebra.Field.ZMod

/-! # Tests for full-grid single-erasure recovery -/

namespace Cslib.CodingTheory.ReedMullerErasureTests

open Finset MvPolynomial ReedMuller

private abbrev V := Fin 1 → ZMod 3
private def a : V := fun _ ↦ 2
private def received : V → ZMod 3 := Function.update (fun z ↦ z 0) a 0

-- The evaluation of X over the ternary line has entries 0, 1, 2. Overwrite the last by 0:
-- the two surviving entries sum to 1, and the unique codeword completion inserts -1 = 2.
example (v : ZMod 3) : Function.update received a v ∈ code (ZMod 3) (Fin 1) 1 ↔ v = 2 := by
  have hcompat : ∃ w ∈ code (ZMod 3) (Fin 1) 1, ∀ z ≠ a, received z = w z := by
    refine ⟨fun z ↦ z 0, mem_code_iff.mpr ⟨X 0, by simp, fun z ↦ by simp⟩,
      fun z hz ↦ Function.update_of_ne hz ..⟩
  rw [update_mem_code_iff_eq_neg_sum_erase (by simp [ZMod.card]) received a hcompat]
  have h : -(∑ z ∈ univ.erase a, received z) = 2 := by decide
  rw [h]

-- At the boundary, X on the binary line has degree 1 = s(q-1). Its value at the origin
-- is 0, but the other entry is 1, so the negative-sum recovery rule fails.
example : let P : MvPolynomial (Fin 1) (ZMod 2) := X 0
    P.totalDegree = Fintype.card (Fin 1) * (Fintype.card (ZMod 2) - 1) ∧
      eval 0 P ≠ -∑ z ∈ univ.erase 0, eval z P := by
  dsimp only
  constructor
  · simp [ZMod.card]
  · simp only [eval_X]
    decide

end Cslib.CodingTheory.ReedMullerErasureTests
