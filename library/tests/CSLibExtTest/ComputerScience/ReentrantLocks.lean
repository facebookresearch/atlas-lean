/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ReentrantLocks

/-!
# Tests for reentrant locks

The first thread has one vertex and the second changes vertex on every edge. The trace uses
the lock named `false`.
-/

namespace CSLibExtTest.ComputerScience.ReentrantLocks

open Cslib Cslib.ReentrantLocks Cslib.Databases Cslib.Scheduling.RealTime.Semaphore

private def loop : LTS Unit (Instruction Bool) := ⟨fun _ _ _ => True⟩
private def toggle : LTS Bool (Instruction Bool) := ⟨fun v _ w => w = !v⟩
private def system := interleaving loop toggle () false

private def counts : ℕ → Bool → ℕ
  | 0 => fun _ => 0
  | n + 1 => fun b => if b then 0 else n + 1

private def state (m n : ℕ) (v : Bool) : Config Unit Bool Bool :=
  (((), counts m), (v, counts n))

-- Acquire twice, release once, take an internal step in the other thread, then hand off.
example : system.2.MTr system.1
    [.inl (.acquire false), .inl (.acquire false), .inl (.release false),
      .inr .cpu, .inl (.release false), .inr (.acquire false)] (state 0 1 false) := by
  refine .stepL (s2 := state 1 0 false) ?_ (.stepL (s2 := state 2 0 false) ?_
    (.stepL (s2 := state 1 0 false) ?_ (.stepL (s2 := state 1 0 true) ?_
      (.stepL (s2 := state 0 0 true) ?_ (.stepL ?_ .refl)))))
  all_goals simp [system, interleaving, loop, toggle, CountStep, state, counts, Bool.forall_bool]

-- A single release from two leaves the other thread blocked.
example : ¬ ∃ y, system.2.Tr (state 1 0 false) (.inr (.acquire false)) y := by
  simp [system, interleaving, CountStep, state, counts]

-- Release at zero is disabled even if the target vector would be unchanged.
example : ¬ ∃ y, system.2.Tr system.1 (.inl (.release false)) y := by
  simp [system, interleaving, CountStep]

-- No implicit control self-loop, even on an internal instruction.
example : ¬ system.2.Tr system.1 (.inr .cpu) system.1 := by
  simp [system, interleaving, toggle]

-- The inactive vertex and counts are fixed separately.
example : ¬ system.2.Tr system.1 (.inl .cpu) (state 0 0 true) := by
  simp [system, interleaving, state]

example : ¬ system.2.Tr (state 1 0 false) (.inr .cpu) (state 0 0 true) := by
  intro h
  have := congrArg (fun p => p.2 false) h.2.2
  contradiction

-- An acquisition must leave the unnamed lock unchanged.
example : ¬ CountStep (counts 0) (counts 0) (.acquire false) (fun _ => 1) := by
  intro h
  exact Nat.one_ne_zero (h.2.2 true (by decide))

-- Even on an unreachable input, the reentry guard checks local ownership.
example : CountStep (counts 1) (counts 1) (.acquire false) (counts 2) := by
  simp [CountStep, counts]

-- Both threads can use this lock, but never at the same time.
example : ¬ system.2.CanReach system.1 (state 1 1 true) := by
  intro reach
  have h := interleaving_mutual_exclusion loop toggle () false reach false
  simp [state, counts] at h

-- A partial release preserves the history witnessing exclusive ownership.
example : HoldsBefore [.lock (0 : Fin 2) false .exclusive, .lock 0 false .exclusive]
    0 false .exclusive 2 := by
  have first : CountStep (counts 0) (counts 0) (.acquire false) (counts 1) := by
    simp [CountStep, counts]
  have again : CountStep (counts 1) (counts 0) (.acquire false) (counts 2) := by
    simp [CountStep, counts]
  have drop : CountStep (counts 2) (counts 0) (.release false) (counts 1) := by
    simp [CountStep, counts]
  have h := first.holdsBefore_iff [] (0 : Fin 2) (by simp [HoldsBefore, counts])
  exact (drop.holdsBefore_iff _ _ (again.holdsBefore_iff _ _ h) false).mpr (by decide)

end CSLibExtTest.ComputerScience.ReentrantLocks
