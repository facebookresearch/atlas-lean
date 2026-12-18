/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.TupleShellRank
meta import MathlibExt.Data.Nat.TupleShellRank

open Nat

-- Any tuple outside the h-cube must rank after *every* member of that cube;
-- identical digit patterns in different shells cannot cause a collision.
example {k h : ℕ} {x : Fin k → ℕ} (i : Fin k) (hi : h < x i) :
    (h + 1) ^ k ≤ tupleShellRank x := by
  by_contra! hn
  have hmem := Finset.mem_range.mpr hn
  rw [← image_tupleShellRank_cube k h] at hmem
  obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hmem
  obtain rfl := tupleShellRank_injective k heq
  exact (Nat.not_lt_of_ge hi) (Finset.mem_range.mp (Fintype.mem_piFinset.mp hy i))

-- This is a property of the actual encoding at arity zero, not just an existence bound.
example (x : Fin 0 → ℕ) : tupleShellRank x = 0 := by
  have hx := tupleShellRank_lt_pow (x := x) (h := 0) (fun i ↦ i.elim0)
  simpa using hx

-- Swapping coordinates in the same max shell changes the computed rank.
/-- info: (9, 21) -/
#guard_msgs in
#eval (tupleShellRank (fun i : Fin 3 ↦ i.val), tupleShellRank (fun i : Fin 3 ↦ 2 - i.val))
