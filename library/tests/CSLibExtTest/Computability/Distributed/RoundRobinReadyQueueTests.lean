/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.RoundRobinReadyQueue
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum

/-!
# Round-robin ready queue examples

At quantum two, job 0 runs three times. Jobs 1 and 2 finish on their first turns,
one early and one exactly at the quantum.
-/

@[expose] public section

namespace Cslib.Distributed.RoundRobin.Tests

private def jobs : List (ℕ × ℕ+) := [(0, 5), (1, 1), (2, 2)]

example : slots 2 ([] : List (ℕ × ℕ+)) = [] := by
  rw [slots]

example : slots 2 jobs = [(0, 2), (1, 1), (2, 2), (0, 2), (0, 1)] := by
  norm_num [jobs, slots, afterTurn]

example : ((slots 2 jobs).map fun s => if s.1 == 0 then s.2 else 0).sum = 5 := by
  rw [sum_slot_ticks 2 jobs (fun j => j == 0)]
  rfl

example : ((slots 2 jobs).map Prod.snd).sum = 8 := by
  have h := sum_slot_ticks 2 jobs (fun _ => true)
  simp only [↓reduceIte] at h
  exact h

example (s : ℕ × ℕ) (h : s ∈ slots 2 jobs) : 0 < s.2 ∧ s.2 ≤ 2 :=
  slot_ticks_bounds 2 jobs s h

-- With half a unit per tick the grant is one time unit, even on an early finish.
example : schedule 2 ⟨1 / 2, by norm_num⟩ [(0, 1), (1, 2)] =
    [(0, 1, 1 / 2), (1, 1, 1)] := by
  norm_num [schedule, slots, afterTurn]

end Cslib.Distributed.RoundRobin.Tests
