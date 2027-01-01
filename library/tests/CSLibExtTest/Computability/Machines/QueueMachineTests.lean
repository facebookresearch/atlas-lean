/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.QueueMachine

open Cslib

namespace CSLibExtTest.Computability.Machines.QueueMachine

-- The initial state consumes one symbol. The other state appends two.
private def alternating : QueueMachine Bool Bool where
  input := {true}
  marker := false
  marker_notMem := by simp
  control := ⟨fun q a => if q then (false, [a, !a]) else (true, []), false⟩

example : alternating.IsSingleConsuming := by
  intro q a h b
  cases q <;> simp [alternating] at *

-- Empty input starts with just the marker. Consuming it leaves a halted configuration.
example : alternating.Terminates [] ∧
    (StateTransition.eval alternating.step (false, [false])).Dom := by
  have h : alternating.Terminates [] := ⟨true, Relation.ReflTransGen.single rfl⟩
  exact ⟨h, (alternating.terminates_iff_eval_dom []).mp h⟩

-- Empty output with a nonempty suffix leaves another step available.
example : alternating.step (false, [true, false]) = some (true, [false]) ∧
    alternating.step (true, [false]) ≠ none := by
  refine ⟨rfl, ?_⟩
  rw [Ne, alternating.step_eq_none_iff]
  simp

-- Enqueue both new symbols behind the untouched suffix.
example : (alternating.step (true, [false, true])).map Prod.snd = some [true, false, true] := by
  rw [alternating.map_snd_step_eq_tagSystem_step]
  rfl

-- The initial state copies its input and never enters the consuming state.
private def unreachable : QueueMachine Bool Bool :=
  { alternating with control := ⟨fun q a => if q then (true, []) else (false, [a]), false⟩ }

example : ¬unreachable.IsSingleConsuming := by
  intro h
  have hbad := unreachable.isSingleConsuming_iff.mp h
    (true, [true, false]) (true, [false]) (true, []) rfl rfl
  exact hbad (by decide)

end CSLibExtTest.Computability.Machines.QueueMachine
