/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.UntimedBackwardSimulation

/-!
# Tests for `CSLibExt.Foundations.Semantics.LTS.UntimedBackwardSimulation`

* A backward simulation that matches one external step by an internal step followed by the
  external one gives trace inclusion.
* The infinite trace of a one-state loop is matched through an image-finite backward simulation,
  which exercises the infinite-trace part.
* By soundness there is no backward simulation from an automaton with a step to one without.
-/

set_option autoImplicit false

namespace CSLibExtTest.Foundations.Semantics.LTS.UntimedBackwardSimulation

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

-- `false` is related to `0` and `true` to `2`.
private def b : Bool → Fin 3 → Prop := fun s u ↦ u = if s then 2 else 0

-- `b` is a backward simulation from `oneStep` to `silentThenStep` with singleton images, so every
-- trace of `oneStep` is one of `silentThenStep`.
example : oneStep.TraceLE silentThenStep := by
  refine ((traceLE_of_backwardSimulation oneStep silentThenStep b (fun s ↦ ⟨_, rfl⟩)
    ?_ ?_).2 fun s ↦ ?_)
  · rintro s rfl u rfl
    rfl
  · rintro s' a s ⟨rfl, rfl, rfl⟩ u rfl
    exact ⟨0, rfl, silentThenStep.move_iff_exists_mTr.2 ⟨[none, some ()], rfl,
      .stepL (Or.inl ⟨rfl, rfl, rfl⟩) (.stepL (Or.inr ⟨rfl, rfl, rfl⟩) .refl)⟩⟩
  · exact (Set.finite_singleton _).subset fun u hu ↦ hu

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

-- The infinite trace of `loop` is one of `silentLoop`, through the backward simulation that
-- relates the state of `loop` to `false` only.
example : (Sum.inr ⟨fun _ ↦ ()⟩ : List Unit ⊕ ωSequence Unit) ∈ silentLoop.traces := by
  have hA : (Sum.inr ⟨fun _ ↦ ()⟩ : List Unit ⊕ ωSequence Unit) ∈ loop.traces :=
    ⟨⟨fun _ ↦ ()⟩, ⟨fun _ ↦ some ()⟩, ⟨⟨rfl, fun _ ↦ rfl⟩⟩,
      id, strictMono_id, fun _ ↦ rfl, fun j _ ↦ ⟨j, rfl⟩⟩
  refine (traceLE_of_backwardSimulation loop silentLoop (fun _ u ↦ u = false)
    (fun _ ↦ ⟨false, rfl⟩) ?_ ?_).2 (fun _ ↦ Set.finite_singleton false) hA
  · rintro _ _ u rfl
    rfl
  · rintro _ a _ rfl u rfl
    exact ⟨false, rfl, silentLoop.move_iff_exists_mTr.2 ⟨[none, some ()], rfl,
      .stepL (Or.inl ⟨rfl, rfl, rfl⟩) (.stepL (Or.inr ⟨rfl, rfl, rfl⟩) .refl)⟩⟩

-- There is no backward simulation from `oneStep` to `stopped`: by soundness it would give the
-- finite trace `[()]` to `stopped`, which has no step.
example (b : Bool → Unit → Prop) (htotal : ∀ s, ∃ u, b s u)
    (hstart : ∀ s ∈ oneStep.start, ∀ u, b s u → u ∈ stopped.start) :
    ¬∀ s' a s, oneStep.Tr s' a s → ∀ u, b s u → ∃ u', b s' u' ∧ stopped.Move u' a.toList u := by
  intro hstep
  have hB : [()] ∈ stopped.finiteTraces :=
    (traceLE_of_backwardSimulation oneStep stopped b htotal hstart hstep).1
      (oneStep.mem_finiteTraces_iff.2 ⟨false, rfl, true, [some ()], rfl, .single _ ⟨rfl, rfl, rfl⟩⟩)
  obtain ⟨_, -, _, labels, hred, hm⟩ := stopped.mem_finiteTraces_iff.1 hB
  cases hm with
  | refl =>
    change ([] : List Unit) = [()] at hred
    nomatch hred
  | stepL h _ => exact h.elim

end CSLibExtTest.Foundations.Semantics.LTS.UntimedBackwardSimulation
