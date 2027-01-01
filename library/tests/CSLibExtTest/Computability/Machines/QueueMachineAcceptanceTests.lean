/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.QueueMachineAcceptance

open Cslib CSLibExt.Computability MetaMathlibExt.BitstringEncoding

namespace CSLibExtTest.Computability.Machines.QueueMachineAcceptance

-- One state. Every symbol is consumed and nothing is appended, so every run empties the queue.
private def erasing : QueueMachine Unit Bool where
  input := {true}
  marker := false
  marker_notMem := by simp
  control := ⟨fun q _ => (q, []), ()⟩

-- One state. Every consumed symbol is appended again, so no run empties the queue.
private def rotating : QueueMachine Unit Bool :=
  { erasing with control := ⟨fun q a => (q, [a]), ()⟩ }

private theorem erasing_terminates : erasing.Terminates [⟨true, rfl⟩] :=
  ⟨(), .tail (.single rfl) rfl⟩

private theorem not_rotating_terminates (x : List rotating.input) : ¬rotating.Terminates x := by
  rintro ⟨q, h⟩
  have hlength (c d : Unit × List Bool) (h : StateTransition.Reaches rotating.step c d) :
      d.2.length = c.2.length := by
    induction h with
    | refl => rfl
    | @tail d d' _ hd ih =>
      rcases d with ⟨q, _ | ⟨a, u⟩⟩
      · cases hd
      · cases hd
        simpa [rotating] using ih
  simpa using hlength _ _ h

-- The state has index `0`, the symbol `false` has index `0` and the symbol `true` has index `1`.
private def entries : ℕ × ℕ × List Bool × ℕ × ℕ × List (List (ℕ × List ℕ)) × List ℕ :=
  (1, 2, [false, true], 0, 0, [[(0, []), (0, [])]], [1])

private theorem description_erasing :
    erasing.description finOneEquiv.symm finTwoEquiv.symm [⟨true, rfl⟩] = bitEncode entries := by
  simp [QueueMachine.description, erasing, entries, finTwoEquiv]

-- The seven entries in order, one line each. All but the last are self-delimiting blocks.
example : (erasing.description finOneEquiv.symm finTwoEquiv.symm [⟨true, rfl⟩]).map Bool.toNat =
    [1, 1, 0,
      1, 0, 1, 1, 0,
      1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0,
      0,
      0,
      1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0,
      1, 1, 0] := by
  rw [description_erasing]
  decide

example : bitDecode (erasing.description finOneEquiv.symm finTwoEquiv.symm [⟨true, rfl⟩]) =
    some entries := by
  rw [description_erasing, bitDecode_bitEncode]

-- The erasing machine with its state and its symbols replaced by their indices.
private def erasingOnIndices : QueueMachine (Fin 1) (Fin 2) where
  input := {1}
  marker := 0
  marker_notMem := by simp
  control := ⟨fun q _ => (q, []), 0⟩

-- It has the same description, so the answer carries over to it.
example : erasingOnIndices.Terminates [⟨1, rfl⟩] := by
  have h : erasingOnIndices.description (.refl _) (.refl _) [⟨1, rfl⟩] = bitEncode entries := by
    simp [QueueMachine.description, erasingOnIndices, entries]
  exact (QueueMachine.terminates_iff_of_description_eq (description_erasing.trans h.symm)).1
    erasing_terminates

-- This Turing machine enters the state `v` at its first step, whatever its input.
private def constant (v : Fin 3) : OneTapeMachine.Machine where
  extraSymbols := 0
  extraStates := 0
  transition _ a := (v, a, .stay)

private def stateAfter (v : Fin 3) (w : List Bool) (t : ℕ) : Fin 3 :=
  (OneTapeMachine.run (constant v) w t).state

private theorem stateAfter_eq (v : Fin 3) (w : List Bool) (t : ℕ) :
    stateAfter v w t = 0 ∨ stateAfter v w t = v := by
  induction t with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [stateAfter, OneTapeMachine.run, Function.iterate_succ_apply', ← OneTapeMachine.run,
      OneTapeMachine.step]
    split
    · exact ih
    · exact .inr rfl

-- Accepting every input is wrong on the rotating machine.
example : ¬QueueMachine.DecidesAcceptance (constant 1) := by
  intro h
  obtain ⟨t, ht, hv⟩ := h rotating finOneEquiv.symm finTwoEquiv.symm []
  have hne : stateAfter 1 _ t ≠ 1 := fun h1 => not_rotating_terminates _ (hv.1 h1)
  have hhalt : stateAfter 1 _ t = 1 ∨ stateAfter 1 _ t = 2 := ht
  have := stateAfter_eq 1 (rotating.description finOneEquiv.symm finTwoEquiv.symm []) t
  omega

-- Rejecting every input is wrong on the erasing machine.
example : ¬QueueMachine.DecidesAcceptance (constant 2) := by
  intro h
  obtain ⟨t, -, hv⟩ := h erasing finOneEquiv.symm finTwoEquiv.symm [⟨true, rfl⟩]
  have hone : stateAfter 2 _ t = 1 := hv.2 erasing_terminates
  have := stateAfter_eq 2 (erasing.description finOneEquiv.symm finTwoEquiv.symm [⟨true, rfl⟩]) t
  omega

-- This machine stays in its initial state, and a decider must halt.
example : ¬QueueMachine.DecidesAcceptance (constant 0) := by
  intro h
  obtain ⟨t, ht, -⟩ := h erasing finOneEquiv.symm finTwoEquiv.symm []
  have hhalt : stateAfter 0 _ t = 1 ∨ stateAfter 0 _ t = 2 := ht
  have := stateAfter_eq 0 (erasing.description finOneEquiv.symm finTwoEquiv.symm []) t
  omega

end CSLibExtTest.Computability.Machines.QueueMachineAcceptance
