/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.TestAndSetMutexStarvation

/-! # Executions of the atomic test-and-set mutex -/

namespace Cslib.Distributed.TestAndSetMutex

-- Test-and-set returns the old bit and sets the new bit in both cases.
example : testAndSet false = (false, true) ∧ testAndSet true = (true, true) := by decide

private def withWaiters : State 3 :=
  [(0, true), (0, true), (1, true), (1, false), (2, true)].foldl (fun s a => step a s) initial

-- The two competing processes can wait at once, with the first still in the critical region.
example : withWaiters.lock = true ∧ withWaiters.pc 0 = .critical ∧
    withWaiters.pc 1 = .trying ∧ withWaiters.pc 2 = .trying := by decide

-- Scheduled critical-section work need not finish on the first move.
example : (step (0, false) withWaiters).pc 0 = .critical ∧
    (step (0, false) withWaiters).lock = true := by decide

private def leaving : State 3 := step (0, true) withWaiters
private def contended : State 3 := step (1, false) leaving
private def released : State 3 := step (0, false) contended

-- Leaving the critical region is not a reset. The attempting waiter still sees the set bit.
example : leaving.pc 0 = .exiting ∧ leaving.lock = true ∧ contended.pc 1 = .trying := by decide

-- Only the exit step resets. The next scheduled waiter (not necessarily the earliest) wins.
example : released.lock = false ∧ released.pc 0 = .remainder ∧
    (step (2, false) released).lock = true ∧ (step (2, false) released).pc 2 = .critical ∧
    (step (2, false) released).pc 1 = .trying := by decide

-- The very same fair run makes system-wide progress and never admits process 1.
example : ∃ (r : ℕ → State 2) (a : ℕ → Action 2), IsRun r a ∧ Fair r a ∧
    (∀ k ≥ 1, (r k).pc 1 = .trying) ∧
    ∀ k ≥ 1, ∃ t ≥ k, (r t).pc 0 = .trying ∧ (r (t + 1)).pc 0 = .critical := by
  obtain ⟨r, a, hr, hs, ht, hw⟩ := starvation_execution
  have hf : Fair r a := fun i k _ => hs i k
  refine ⟨r, a, hr, hf, hw, fun k hk => ?_⟩
  obtain ⟨t, ht', j, hp, hq⟩ := (deadlock_free 2 r a hr hf ht).1 k ⟨1, hw k hk⟩
  have hj : j = 0 ∨ j = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j
  rcases hj with rfl | rfl
  · exact ⟨t, ht', hp, hq⟩
  · have h := hw (t + 1) (by omega)
    rw [h] at hq
    exact Region.noConfusion hq

end Cslib.Distributed.TestAndSetMutex
