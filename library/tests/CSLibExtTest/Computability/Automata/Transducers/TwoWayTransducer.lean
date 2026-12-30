/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Transducers.TwoWayTransducer
import Mathlib.Data.Fintype.EquivFin

/-! # Tests for two-way finite transducers -/

namespace Cslib.Automata.TwoWayTransducer.Test

open Turing (Dir)

private def bounce : TwoWayTransducer Unit Bool where
  start := ()
  accept := Set.univ
  transitions := {((), .inr .left, .right, (), []), ((), .inr .right, .left, (), []),
    ((), .inl true, .right, (), [false, true]), ((), .inl true, .right, (), [true])}
  marker := by
    intro p side d q u h
    simp at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

-- Even on the empty word a step is needed, and the right marker has an outgoing move.
example : ([], []) ∈ bounce.transduction := by
  refine (bounce.mem_transduction_iff).2 ⟨(), Set.mem_univ _, ?_⟩
  exact .step (a := .inr .left) (d := .right) (u := []) .init rfl (by decide) rfl

-- The same letter can give two outputs. The run can also return from the right marker.
example : Transducer.Translates bounce [true] [false, true, true] := by
  have h₁ : bounce.Run [true] () 1 [] :=
    .step (a := .inr .left) (d := .right) (u := []) .init rfl (by decide) rfl
  have h₂ : bounce.Run [true] () 2 [false, true] :=
    .step (a := .inl true) (d := .right) (u := [false, true]) h₁ rfl (by decide) rfl
  have h₃ : bounce.Run [true] () 1 [false, true] :=
    .step (a := .inr .right) (d := .left) (u := []) h₂ rfl (by decide) rfl
  change ([true], [false, true, true]) ∈ bounce.transduction
  rw [mem_transduction_iff]
  exact ⟨(), Set.mem_univ _, .step (a := .inl true) (d := .right) (u := [true]) h₃ rfl
    (by decide) rfl⟩

-- A final state alone is insufficient: the head cannot reach the right marker.
example (v : List Bool) : ([], v) ∉ ({ bounce with transitions := ∅, marker := by simp } :
    TwoWayTransducer Unit Bool).transduction := by
  rw [mem_transduction_iff]
  rintro ⟨q, _, h⟩
  cases h with
  | step _ _ edge _ => simp at edge

end Cslib.Automata.TwoWayTransducer.Test
