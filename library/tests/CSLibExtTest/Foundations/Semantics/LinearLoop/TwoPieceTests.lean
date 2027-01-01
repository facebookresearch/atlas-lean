/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LinearLoop.TwoPiece
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Regression tests for the two sign branches, halting and the binary code. -/

open Cslib.Semantics.LinearLoop

private def swapIfPositive : TwoPieceLoop where
  n := 2
  p := 1
  i := 0
  B := !![0, 1]
  b := ![1]
  A₀ := !![1, 0; 0, 1]
  A₁ := !![0, 1; 1, 0]

-- The boundary belongs to the identity path, so this state repeats forever.
example : swapIfPositive.InfiniteExecution (fun _ ↦ ![0, 2]) := by
  intro t
  refine (swapIfPositive.step_eq_some_iff ![0, 2] ![0, 2]).mpr ?_
  exact ⟨by unfold TwoPieceLoop.guard; decide,
    Or.inl ⟨by decide, by funext j; fin_cases j <;> decide⟩⟩

-- The first positive integer selects the swap path.
example : IntegerStep swapIfPositive.paths ![1, 2] ![2, 1] := by
  refine (swapIfPositive.integerStep_iff_step ![1, 2] ![2, 1]).mpr ?_
  refine (swapIfPositive.step_eq_some_iff ![1, 2] ![2, 1]).mpr ?_
  exact ⟨by unfold TwoPieceLoop.guard; decide,
    Or.inr ⟨by decide, by funext j; fin_cases j <;> decide⟩⟩

example : swapIfPositive.fields = [2, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] := by
  decide

-- Equal updates and an impossible guard are allowed.
private def blocked : TwoPieceLoop where
  n := 1
  p := 1
  i := 0
  B := 0
  b := ![1]
  A₀ := 0
  A₁ := 0

example (x : blocked.State) : blocked.step x = none := by
  apply (blocked.step_eq_none_iff x).mpr
  refine ⟨0, ?_⟩
  change Fin 1 → ℤ at x
  change Matrix.mulVec (0 : Matrix (Fin 1) (Fin 1) ℤ) x 0 < 1
  rw [Matrix.zero_mulVec]
  decide

example : TwoPieceLoop.block (-6) = [1, 1, 1, 1, 0, 1, 1, 0] := by decide

-- The leading one precedes the blocks of 1, 1, 1, 0, 1, 0, 0.
example : 357909828 ∈ TwoPieceLoop.ValidCode := ⟨blocked, by decide⟩

example : 0 ∉ TwoPieceLoop.ValidCode := TwoPieceLoop.zero_notMem_validCode
