/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.CounterGroup
import CSLibExt.TheoryOfComputation.CounterGroup.Presentation

/-!
# Counter-group checks
-/

open CounterGroup CounterGroup.Model Cslib.Decidability

-- Halt without executing an instruction.
example (x : ℕ) : (tape []).encode [] (counterInit [x]) = 1 :=
  Tape.halted _ (Model.rules []) _ (Nat.zero_le _)

-- The same program loops at zero but falls through for every positive input.
private def loop : List CounterInstr := [.jz 0 0]

example : (tape loop).encode loop (counterInit [0]) ≠ 1 := by
  intro h
  obtain ⟨t, ht⟩ := sound loop 0 h
  have fixed : counterStep loop (counterInit [0]) = counterInit [0] := by rfl
  rw [counterExecN, Function.iterate_fixed fixed] at ht
  exact Nat.not_succ_le_zero _ ht

example (n : ℕ) : (tape loop).encode loop (counterInit [n+1]) = 1 := by
  change (tape loop).run (counterInit [n+1]).regs (axes loop)
    (main (axes loop) (weight loop 0)) = 1
  rw [run_eq loop (l := axes loop) (List.nodup_dedup _)]
  let v := fun i => if i ∈ axes loop then (counterInit [n+1]).regs i else 0
  have h : ∃ t, loop.length ≤ (counterExecN loop t ⟨0,v⟩).pc := by
    refine ⟨1, ?_⟩
    simp [loop, counterExecN, counterStep, v, axes, counterInit]
  change plus (fun _ => weight loop 0 v) = 1
  have e : weight loop 0 v = 0 := by classical exact ite_eq_left h
  rw [e, plus_zero]
