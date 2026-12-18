/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CountingCookLevin.Parsimony

/-! Tests for the uniqueness clauses and the parsimony of the counting Cook–Levin formula. -/

namespace Cslib.Complexity.CountingCookLevinTests

open Cslib.Complexity.DenseSAT Cslib.Complexity.CountingCookLevin

/-- A negative pair clause over three variables has two negative slots and one empty slot. -/
example : negPair 3 0 2 = [some false, none, some false] := by decide

/-- A block of three variables has the three pair clauses `(0,1)`, `(0,2)`, `(1,2)`. -/
example : blockPairs 3 0 3 =
    [negPair 3 0 1, negPair 3 0 2, negPair 3 1 2] := by decide

/-- Two true variables of one block violate its pair clauses. -/
example : ¬ cnfSat (blockPairs 3 0 3) [true, true, false] := by
  intro h
  have := negPair_sound
    (h _ (mem_blockPairs (V := 3) (b := 0) (show 0 < 1 by omega) (show 1 < 3 by omega)))
  simp at this

/-- One true variable per block satisfies its pair clauses. -/
example : cnfSat (blockPairs 3 0 3) [false, true, false] := by
  refine blockPairs_sat (fun u hu => by omega) (fun u w huw hw => ?_)
  rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;>
    rcases (show w = 1 ∨ w = 2 by omega) with rfl | rfl <;> simp_all

end Cslib.Complexity.CountingCookLevinTests
