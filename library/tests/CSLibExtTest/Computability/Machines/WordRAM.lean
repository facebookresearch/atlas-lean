/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.WordRAM

/-! # Tests for the word-RAM model -/

namespace CSLibExtTest.Computability.Machines.WordRAM

open Cslib.Computability.Machines.WordRAM

-- Linear width and space are admissible without a logarithmic upper bound.
-- The load reads the old address from the very register that receives the input word.
example : RunsIn [.load 0 0] id id (n := 2) (fun _ => 3#2) 1
    ⟨1, Function.update (fun _ => 0) 0 3#2, fun _ => 3#2⟩ := by
  rw [runsIn_iff]
  refine ⟨fun m => ⟨Nat.le_refl m, Nat.le_of_lt Nat.lt_two_pow_self⟩, ?_⟩
  simp [runExact_succ, step_load, runExact_zero]

example : FineGrainedWidth Nat.log2 := by
  rw [fineGrainedWidth_iff]
  exact ⟨1, 0, fun n _ => by simp⟩

-- Arithmetic wraps in both directions; division and remainder are unsigned.
example : Op.add.eval 14#4 5#4 = 3#4 := by rw [Op.eval_add]; rfl
example : Op.sub.eval 0#4 1#4 = 15#4 := by rw [Op.eval_sub]; rfl
example : Op.mul.eval 7#4 5#4 = 3#4 := by rw [Op.eval_mul]; rfl
example : Op.div.eval 15#4 4#4 = 3#4 := by rw [Op.eval_div]; rfl
example : Op.mod.eval 15#4 4#4 = 3#4 := by rw [Op.eval_mod]; rfl
example : Op.div.eval 12#4 0#4 = 0#4 := by rw [Op.eval_div]; rfl
example : Op.mod.eval 12#4 0#4 = 12#4 := by rw [Op.eval_mod]; rfl
example : Op.and.eval 10#4 6#4 = 2#4 := by rw [Op.eval_and]; rfl
example : Op.or.eval 10#4 6#4 = 14#4 := by rw [Op.eval_or]; rfl
example : Op.xor.eval 10#4 6#4 = 12#4 := by rw [Op.eval_xor]; rfl
example : Op.not.eval 10#4 6#4 = 5#4 := by rw [Op.eval_not]; rfl
example : Op.shl.eval 10#4 1#4 = 4#4 := by rw [Op.eval_shl]; rfl
example : Op.shr.eval 10#4 1#4 = 5#4 := by rw [Op.eval_shr]; rfl
example : Op.shl.eval 15#4 4#4 = 0#4 := by rw [Op.eval_shl]; rfl
example : Op.shr.eval 15#4 5#4 = 0#4 := by rw [Op.eval_shr]; rfl
example : Op.lt.eval 15#4 0#4 = 0#4 := by rw [Op.eval_lt]; rfl
example : Op.le.eval 15#4 15#4 = 1#4 := by rw [Op.eval_le]; rfl
example : Op.eq.eval 0#0 0#0 = 0#0 := by rw [Op.eval_eq]; rfl

private def start : State 3 8 := ⟨0, fun _ => 0, fun a => BitVec.ofNat 3 a.val⟩

-- Use the highest address, branch past a store, and check the exact halt time.
private def program : List Instruction :=
  [.literal 0 15, .load 1 0, .compute 2 .add 1 0, .branch 2 4 5, .store 3 1, .store 3 2]

example : runExact program 4 start = none ∧
    (runExact program 5 start).map (fun s => (s.mem 0, s.mem 1)) = some (6#3, 1#3) ∧
    runExact program 6 start = none := by
  simp [program, start, runExact_zero, runExact_succ, step_literal, step_load, step_compute,
    step_branch, step_store, Function.update]

example : runExact [] 0 start = some start := by rw [runExact_zero]; rfl
example : runExact [.branch 0 0 1] 3 start = none := by
  simp [start, runExact_zero, runExact_succ, step_branch]

-- Storing the address register itself succeeds exactly when the cell exists.
private def small : State 3 5 := ⟨0, fun _ => 5, fun _ => 0⟩

example : (step (.store 0 0) { small with reg := fun _ => 4 }).map (fun s => s.mem 4) =
    some 4#3 := by rw [step_store]; rfl
example : step (.load 0 0) small = none := by rw [step_load]; rfl
example : step (.store 0 0) small = none := by rw [step_store]; rfl
example : step (.load 0 0) (⟨0, fun _ => 0, fun _ => 0⟩ : State 0 0) = none := by
  rw [step_load]; rfl

end CSLibExtTest.Computability.Machines.WordRAM
