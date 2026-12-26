/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.UntimedForwardSimulation

/-! # Regression tests for forward simulations of untimed automata -/

set_option autoImplicit false

namespace CSLibExtTest.Foundations.Semantics.LTS.UntimedForwardSimulation

open Cslib Cslib.LTS Cslib.LTS.UntimedAutomaton

-- One external step from `false` to `true`.
private def oneStep : UntimedAutomaton Bool Unit where
  Tr s label t := s = false ∧ label = some () ∧ t = true
  start := {false}
  start_nonempty := ⟨false, rfl⟩

-- The same external step, after an internal one: `0` to `1` silently, then `1` to `2`.
private def silentThenStep : UntimedAutomaton (Fin 3) Unit where
  Tr s label t := (s = 0 ∧ label = none ∧ t = 1) ∨ (s = 1 ∧ label = some () ∧ t = 2)
  start := {0}
  start_nonempty := ⟨0, rfl⟩

-- No steps at all.
private def stopped : UntimedAutomaton Unit Unit where
  Tr _ _ _ := False
  start := {()}
  start_nonempty := ⟨(), rfl⟩

private def r : Bool → Fin 3 := fun b ↦ if b then 2 else 0

-- `r` matches the external step by the internal step followed by the external one.
private theorem r_isRefinement : oneStep.IsRefinement silentThenStep r := by
  refine ⟨?_, ?_⟩
  · rintro s rfl
    rfl
  · rintro s' a s ⟨rfl, rfl, rfl⟩
    exact silentThenStep.move_iff_exists_mTr.2 ⟨[none, some ()], rfl,
      .stepL (Or.inl ⟨rfl, rfl, rfl⟩) (.stepL (Or.inr ⟨rfl, rfl, rfl⟩) .refl)⟩

-- The refinement is a forward simulation, so every trace of `oneStep` is one of `silentThenStep`.
example : oneStep.TraceLE silentThenStep :=
  (traceLE_of_forwardSimLE oneStep silentThenStep silentThenStep).1
    ⟨_, (traceLE_of_forwardSimLE oneStep silentThenStep silentThenStep).2.2.2 r r_isRefinement⟩

-- The empty relation is no forward simulation: the start condition fails.
example : ¬oneStep.IsForwardSimulation silentThenStep fun _ _ ↦ False := by
  rintro ⟨hstart, -⟩
  obtain ⟨_, -, h⟩ := hstart false rfl
  exact h

-- There is no forward simulation from `oneStep` to `stopped`: by soundness it would give the
-- trace `[()]` to `stopped`, which has no step.
example : ¬oneStep.ForwardSimLE stopped := by
  intro h
  have hA : (Sum.inl [()] : List Unit ⊕ ωSequence Unit) ∈ oneStep.traces :=
    oneStep.mem_finiteTraces_iff.2 ⟨false, rfl, true, [some ()], rfl, .single _ ⟨rfl, rfl, rfl⟩⟩
  have hB : [()] ∈ stopped.finiteTraces := (traceLE_of_forwardSimLE oneStep stopped stopped).1 h hA
  obtain ⟨_, -, _, labels, hred, hm⟩ := stopped.mem_finiteTraces_iff.1 hB
  cases hm with
  | refl =>
    change ([] : List Unit) = [()] at hred
    nomatch hred
  | stepL h _ => exact h.elim

-- One state with an external self-loop.
private def loop : UntimedAutomaton Unit Unit where
  Tr _ label _ := label = some ()
  start := {()}
  start_nonempty := ⟨(), rfl⟩

-- Two states: an internal step from `false` to `true`, then an external one back.
private def silentLoop : UntimedAutomaton Bool Unit where
  Tr s label t := (s = false ∧ label = none ∧ t = true) ∨ (s = true ∧ label = some () ∧ t = false)
  start := {false}
  start_nonempty := ⟨false, rfl⟩

private theorem loop_isForwardSimulation :
    loop.IsForwardSimulation silentLoop fun _ u ↦ u = false := by
  refine ⟨fun _ _ ↦ ⟨false, rfl, rfl⟩, ?_⟩
  rintro _ a _ rfl u' rfl
  exact ⟨false, rfl, silentLoop.move_iff_exists_mTr.2
    ⟨[none, some ()], rfl, .stepL (Or.inl ⟨rfl, rfl, rfl⟩) (.stepL (Or.inr ⟨rfl, rfl, rfl⟩) .refl)⟩⟩

-- The infinite trace of `loop` is one of `silentLoop`: each external step is matched by an
-- internal step followed by an external one.
example : (Sum.inr ⟨fun _ ↦ ()⟩ : List Unit ⊕ ωSequence Unit) ∈ silentLoop.traces := by
  have hA : (Sum.inr ⟨fun _ ↦ ()⟩ : List Unit ⊕ ωSequence Unit) ∈ loop.traces :=
    ⟨⟨fun _ ↦ ()⟩, ⟨fun _ ↦ some ()⟩, ⟨⟨rfl, fun _ ↦ rfl⟩⟩,
      id, strictMono_id, fun _ ↦ rfl, fun j _ ↦ ⟨j, rfl⟩⟩
  exact (traceLE_of_forwardSimLE loop silentLoop silentLoop).1 ⟨_, loop_isForwardSimulation⟩ hA

-- Forward simulations compose: `loop` to `silentLoop` to itself.
example : loop.ForwardSimLE silentLoop :=
  (traceLE_of_forwardSimLE loop silentLoop silentLoop).2.2.1 ⟨_, loop_isForwardSimulation⟩
    (traceLE_of_forwardSimLE silentLoop silentLoop silentLoop).2.1

end CSLibExtTest.Foundations.Semantics.LTS.UntimedForwardSimulation
