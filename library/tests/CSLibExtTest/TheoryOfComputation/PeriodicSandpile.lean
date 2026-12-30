/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.PeriodicSandpile
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for periodic sandpile inputs
-/

namespace CSLibExtTest.TheoryOfComputation.PeriodicSandpile

open Cslib.AbelianSandpileWanted

example (k : ℤ) : IsPeriodicSandpile (fun _ => k) := by
  rw [isPeriodicSandpile_iff]
  exact ⟨fun _ => 1, fun _ => le_rfl, fun _ _ _ => rfl⟩

example (S : SandpileConfig) (h : IsPeriodicPlusFinite S) :
    ∃ B : SandpileConfig, IsPeriodicSandpile B ∧ B ≤ S := by
  obtain ⟨B, hB, hle, _⟩ := (isPeriodicPlusFinite_iff S).mp h
  exact ⟨B, hB, hle⟩

example (c : PeriodicSandpileCode) : c.decode.additions = [] := by simp

example (c : PeriodicSandpileCode) : c.decode.nx = c.1 + 1 := by
  rw [PeriodicSandpileCode.decode_def]

-- A 2 × 1 × 2 box with a deficit at the origin and one missing entry.
private def box : PeriodicSandpileCode := (1, 0, 1, [(1, 3), (6, 0), (4, 1)])

example : box.decode.toConfig 0 = -2 ∧
    box.decode.toConfig ![0, 5, -1] = 6 ∧
    box.decode.toConfig ![-1, 0, 0] = 3 ∧
    box.decode.toConfig ![1, 0, 1] = 0 ∧
    box.decode.toConfig ![2, 0, 2] = -2 ∧
    topple box.decode.toConfig ![0, 0, 1] 0 = -1 := by
  rw [PeriodicSandpileCode.decode_def]
  decide

-- Unit periods and an excess entry. Additions apply at a vertex, not its translates.
private def extra : PeriodicPlusFiniteSandpile :=
  { PeriodicSandpileCode.decode (0, 0, 0, [(2, 0), (7, 0)]) with
    additions := [(0, 1), (0, 3)] }

example : extra.toConfig 0 = 6 ∧ extra.toConfig ![1, 0, 0] = 2 := by
  unfold extra
  rw [PeriodicSandpileCode.decode_def]
  decide

end CSLibExtTest.TheoryOfComputation.PeriodicSandpile
