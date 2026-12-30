/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.ObliviousRAM.BallsAndBins

/-! # Tests for balls-and-bins plays with positive size and holding capacity -/

namespace Cslib.Security.ObliviousRAM.BallsAndBins

example (m b : ℕ+) : IsLegalPlay b (⟨[], ()⟩ : Play m) := rfl

example (m b : ℕ+) (i : Fin m) :
    (Play.replay (m := m) ⟨[], ()⟩ b).map (fun s ↦ (s.cells i, s.held)) = some (some i, ∅) := rfl

-- At the smallest size and capacity, a full hand can still idle and place.
example : IsLegalPlay 1 (⟨[(.take, 0, ()), (.idle, 0, ()), (.place 0, 0, ())], ()⟩ : Play 1) := rfl

-- Idle on both occupied and empty cells, place the first of two held balls in the
-- other's cell, then take it again. The final hand must reflect the new occupant.
private def transfer : Play 2 :=
  ⟨[(.idle, 0, ()), (.take, 0, ()), (.take, 1, ()), (.idle, 1, ()), (.place 0, 1, ()),
    (.take, 1, ()), (.place 1, 0, ())], ()⟩

example : transfer.accessPattern = [0, 0, 1, 1, 1, 1, 0] := rfl

example : transfer.hiddenActions = [.idle, .take, .take, .idle, .place 0, .take, .place 1] := rfl

example : IsLegalPlay 2 transfer := rfl

example : (transfer.replay 2).map (fun s ↦ (s.cells 0, s.cells 1, s.held)) =
    some (some 1, none, {0}) := rfl

-- The same second take fails at capacity one.
example : ¬ IsLegalPlay 1 transfer := by unfold IsLegalPlay; decide

-- Spare capacity does not allow taking from an empty cell.
example : ¬ IsLegalPlay 2 (⟨[(.take, 0, ()), (.take, 0, ())], ()⟩ : Play 2) := by
  unfold IsLegalPlay
  decide

-- A held ball cannot overwrite an occupied cell.
example : ¬ IsLegalPlay 1 (⟨[(.take, 0, ()), (.place 0, 1, ())], ()⟩ : Play 2) := by
  unfold IsLegalPlay
  decide

-- Even an empty cell cannot receive an unheld ball.
example : ¬ IsLegalPlay 1 (⟨[(.take, 0, ()), (.place 1, 0, ())], ()⟩ : Play 2) := by
  unfold IsLegalPlay
  decide

end Cslib.Security.ObliviousRAM.BallsAndBins
