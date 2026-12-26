/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.BroadcastNetwork
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Tests for broadcast protocols

* With two processes, a broadcast moves the other process, which can receive the message, and a
  process that can receive the message cannot ignore it.
* A single process broadcasts alone.
* A finite execution, a reachable configuration, and an infinite execution in which no process
  ever changes state.
* A protocol that is Wait-Only, and one with a state that both broadcasts and receives.
-/

open Cslib.Distributed.BroadcastNetwork

-- From state `0` a process broadcasts the message and moves to `1`; a process in state `0` can
-- also receive the message and move to `2`.
private def demo : Protocol (Fin 3) Unit where
  init := 0
  trans := {(0, .broadcast (), 1), (0, .receive (), 2)}

-- A process that broadcasts moves to `1`, and a process that waits in `1` receives and moves to
-- `2`, so no state both broadcasts and receives.
private def waiting : Protocol (Fin 3) Unit where
  init := 0
  trans := {(0, .broadcast (), 1), (1, .receive (), 2)}

-- The only transition broadcasts and stays in `0`.
private def loop : Protocol (Fin 1) Unit where
  init := 0
  trans := {(0, .broadcast (), 0)}

-- With two processes, process `0` broadcasts and process `1`, which can receive, moves to `2`.
example : demo.Step ![0, 0] ![1, 2] := by
  refine ⟨(0, (0, .broadcast (), 1)), Or.inl rfl, (), rfl, rfl, rfl, fun e' he' => Or.inl ?_⟩
  fin_cases e'
  · exact absurd rfl he'
  · exact Or.inr rfl

-- A process able to receive the message cannot ignore it.
example : ¬ demo.Step ![0, 0] ![1, 0] := by
  rintro ⟨⟨e, t⟩, ht, a, hb, he, he', hrest⟩
  simp only [demo, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · fin_cases e
    · rcases hrest 1 (by decide) with h | ⟨h, -⟩
      · simp [demo] at h
      · exact h ⟨2, Or.inr rfl⟩
    · simp at he'
  · simp at hb

-- A single process broadcasts alone.
example : demo.Step ![0] ![1] :=
  ⟨(0, (0, .broadcast (), 1)), Or.inl rfl, (), rfl, rfl, rfl,
    fun e' he' => (he' (Subsingleton.elim e' 0)).elim⟩

example : demo.Reaches ![0, 0] ![1, 2] := by
  refine Relation.ReflTransGen.single ?_
  refine ⟨(0, (0, .broadcast (), 1)), Or.inl rfl, (), rfl, rfl, rfl, fun e' he' => Or.inl ?_⟩
  fin_cases e'
  · exact absurd rfl he'
  · exact Or.inr rfl

-- A finite execution of two configurations.
example : demo.IsExecution (ℓ := 1) ![![0, 0], ![1, 2]] := by
  refine ⟨fun e => by fin_cases e <;> rfl, fun i => ?_⟩
  fin_cases i
  refine ⟨(0, (0, .broadcast (), 1)), Or.inl rfl, (), rfl, rfl, rfl, fun e' he' => Or.inl ?_⟩
  fin_cases e'
  · exact absurd rfl he'
  · exact Or.inr rfl

-- An infinite execution: every process stays in `0` forever.
example : loop.IsInfiniteExecution (n := 2) fun _ _ => 0 := by
  refine ⟨fun _ => rfl, fun i => ⟨(0, (0, .broadcast (), 0)), rfl, (), rfl, rfl, rfl, ?_⟩⟩
  intro e' _
  refine Or.inr ⟨?_, rfl⟩
  rintro ⟨q', h⟩
  simp [loop] at h

example : waiting.IsWaitOnly := by
  intro q
  fin_cases q
  · exact Or.inl fun a q' h => by simp [waiting] at h
  · exact Or.inr fun a q' h => by simp [waiting] at h
  · exact Or.inl fun a q' h => by simp [waiting] at h

-- State `0` of `demo` both broadcasts and receives.
example : ¬ demo.IsWaitOnly := by
  intro h
  rcases h 0 with h | h
  · exact h () 2 (Or.inr rfl)
  · exact h () 1 (Or.inl rfl)

example : demo.receivable 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨2, Or.inr rfl⟩
