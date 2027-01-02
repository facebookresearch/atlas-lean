/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.MultiwordCounter.Decrement

/-! # Boundary cases for word-RAM counters and the construction trace -/

namespace CSLibExtTest.Computability.Machines.MultiwordCounter

open Cslib.Computability.Machines.WordRAM
open Cslib.Computability.Machines.WordRAM.MultiwordCounter

-- Round once, not after each multiplication by 4/3.
example : loopCount 0 = 1 ∧ loopCount 1 = 6 ∧ loopCount 2 = 13 ∧ loopCount 3 = 24 := by
  decide

-- The raw word sum wraps, but the high part is still 15, not 7.
example : Op.add.eval 15#4 15#4 = 14#4 ∧
    (Op.add.eval (Op.add.eval (Op.shr.eval 15#4 1) (Op.shr.eval 15#4 1))
      (Op.mul.eval (Op.and.eval 15#4 1) (Op.and.eval 15#4 1))).toNat = 15 := by
  exact ⟨by rw [Op.eval_add]; rfl, (digit_and_carry (by decide) 15#4 15#4).2⟩

-- A full array: both the starting address and the low word of the length are zero.
private def full (i : ℕ) : State 2 4 :=
  ⟨0, fun r => if r = 1 then 1 else 0, fun j => if j.val = i then 1 else 0⟩

example : ∃ u, runExact (scan true) 38 (full 3) = some u ∧
    Stores u 4 7 ∧ u.reg 4 ≠ 0 := by
  have h : Stores (full 3) 4 8 := by simp [Stores, full, DigitsAt]
  obtain ⟨u, run, out, flag, _⟩ := run_scan h true (by decide)
  exact ⟨u, run, out, fun hz => absurd (flag.mp hz) (by decide)⟩

-- High zero padding does not interfere with the test after the last decrement.
example : ∃ u, runExact (scan true) 38 (full 0) = some u ∧
    Stores u 4 0 ∧ u.reg 4 = 0 := by
  have h : Stores (full 0) 4 1 := by simp [Stores, full, DigitsAt]
  obtain ⟨u, run, out, flag, _⟩ := run_scan h true (by decide)
  exact ⟨u, run, out, flag.mpr rfl⟩

-- No digit access is needed even on a zero-width machine with no cells.
example (s : State 0 0) : ∃ u, runExact (scan false) 6 { s with pc := 0 } = some u ∧
    u.reg 4 = 0 := by
  have h : Stores s 0 0 := by
    exact ⟨by decide, le_rfl, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (s.reg 0).isLt),
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (s.reg 1).isLt), rfl⟩
  obtain ⟨u, run, _, flag, _⟩ := run_scan h false (by decide)
  exact ⟨u, run, flag.mpr rfl⟩

-- A one-call trace for the unit target only: two branch tests, two data instructions and
-- one control instruction. Register 3 supplies the addend, register 4 initially says to go.
private def start : State 1 1 :=
  ⟨0, fun r => if r = 3 ∨ r = 4 then 1 else 0, fun _ => 0⟩

example : Build [.store 0 3, .literal 0 1] [.literal 4 0] 1 start 0 1 5 := by
  let u : State 1 1 := ⟨2, Function.update start.reg 0 1,
    Function.update start.mem 0 1⟩
  let v : State 1 1 := ⟨1, Function.update u.reg 4 0, u.mem⟩
  refine .more (u := u) (v := v) (ℓ := 0) (m := 1) (t₁ := 2) (t₂ := 1) (t := 1)
    (by decide) ?_ ?_ ?_ ?_ (.stop rfl ?_)
  · simp [Stores, start, DigitsAt]
  · simp [runExact_succ, runExact_zero, step_store, step_literal, start, u]
  · simp [Stores, u, start, DigitsAt]
  · simp [runExact_succ, runExact_zero, step_literal, v]
  · simp [Stores, v, u, start, DigitsAt]

end CSLibExtTest.Computability.Machines.MultiwordCounter
