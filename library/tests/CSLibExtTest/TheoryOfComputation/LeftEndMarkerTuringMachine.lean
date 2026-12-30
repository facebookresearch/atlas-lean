/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.LeftEndMarkerTuringMachine
import Mathlib.Data.Fintype.Basic

/-!
# Tests for `CSLibExt.TheoryOfComputation.LeftEndMarkerTuringMachine`

A machine with the states `false` (initial) and `true` (halt) and the tape symbols `false`
(blank) and `true`, whose only transition moves right into the halt state: its initial
configuration is a configuration, and it halts with empty input, since after one step cell `1`
holds the halt state.
-/

namespace CSLibExtTest.TheoryOfComputation.LeftEndMarkerTuringMachine

open Cslib.LeftEndMarkerTuringMachine

/-- The test machine: it moves right from the marker into the halt state. -/
private def M₀ : Machine Bool Bool where
  finite_states := inferInstance
  finite_symbols := inferInstance
  init := false
  halt := true
  blank := false
  transition _ _ := (true, .right)
  marker_right _ := rfl

example : IsConfiguration M₀ (initial M₀) := by
  refine ⟨⟨1, fun m hm => ?_⟩, Or.inr ⟨⟨false, rfl⟩, fun j hj => ⟨false, ?_⟩⟩⟩
  · simp [initial, M₀, show m ≠ 0 by omega]
  · simp [initial, M₀, show j ≠ 0 by omega]

example : HaltsOnEmpty M₀ := by
  refine ⟨1, 1, some false, ?_⟩
  have h : ∃ i, ((initial M₀) i).state?.isSome := ⟨0, rfl⟩
  have h0 : Nat.find h = 0 := (Nat.find_eq_zero h).mpr rfl
  have hC : computation M₀ 1 = successor M₀ (initial M₀) := rfl
  rw [hC, successor, dite_eq_left h, h0]
  simp [initial, Cell.enter, M₀, Function.update]

end CSLibExtTest.TheoryOfComputation.LeftEndMarkerTuringMachine
