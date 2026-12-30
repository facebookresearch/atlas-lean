/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.AsyncMessagePassingCrash

/-! Tests of execution-wide faultiness, a finite execution and delivery counts. -/

set_option autoImplicit false

namespace Cslib.Distributed.AsyncMessagePassing.CrashTests

open Filter CrashExecution

private def silent : Protocol (⊤ : Digraph Bool) Unit Unit where
  init _ := Set.univ
  trans _ _ _ := ((), 0)
  adj_of_mem_trans _ _ _ _ _ := trivial

private def blank : Config Bool Unit Unit := ⟨fun _ ↦ (), fun _ _ ↦ 0⟩

private theorem compute (p : Bool) : silent.lts.Tr blank ⟨p, 0⟩ blank := by
  have h : silent.applyEvent blank ⟨p, 0⟩ = blank := by
    ext
    simp [Protocol.applyEvent, silent, blank]
  simpa only [h] using silent.lts_tr_computation blank p

-- Process false takes the first step, crashes, and is faulty for the whole run.
private def oneCrash : CrashExecution silent where
  states := ⟨fun _ ↦ blank⟩
  events n := some ⟨decide (0 < n), 0⟩
  crashedBy n := {p | p = false ∧ 0 < n}
  mono _ _ h _ hp := ⟨hp.1, hp.2.trans_le h⟩
  initial := ⟨fun _ ↦ trivial, fun _ _ ↦ rfl⟩
  step := by
    rintro n e he
    obtain rfl := Option.some.inj he
    exact ⟨by simp, compute _⟩
  ended := by simp

example : oneCrash.events 0 = some ⟨false, 0⟩ ∧ false ∈ oneCrash.faulty :=
  ⟨rfl, 1, rfl, Nat.zero_lt_one⟩

example : oneCrash.IsFair := by
  constructor
  · intro p hp
    cases p with
    | false => exact (hp ⟨1, rfl, Nat.zero_lt_one⟩).elim
    | true =>
      apply frequently_atTop.mpr
      intro n
      exact ⟨n + 1, Nat.le_succ _, by simp [oneCrash]⟩
  · intro n i j _ m
    exact ⟨n, le_rfl, Nat.zero_le _⟩

-- No survivor is required when the protocol has no further events.
private def allCrashed : CrashExecution silent where
  states := ⟨fun _ ↦ blank⟩
  events _ := none
  crashedBy _ := Set.univ
  mono := monotone_const
  initial := ⟨fun _ ↦ trivial, fun _ _ ↦ rfl⟩
  step := by simp
  ended := by simp

example : allCrashed.IsFair := by
  have h (p : Bool) : p ∉ allCrashed.correct := fun hp ↦ hp ⟨0, trivial⟩
  simp [IsFair, h]

private def batch : Event Bool Unit := ⟨true, {(false, ()), (true, ()), (false, ())}⟩

example : deliveredCopies false true () (some batch) = 2 := by decide
example : deliveredCopies true true () (some batch) = 1 := by decide
example : deliveredCopies false false () (some batch) = 0 := by decide

end Cslib.Distributed.AsyncMessagePassing.CrashTests
