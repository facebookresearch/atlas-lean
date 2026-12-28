/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.GarbageCollection.RecursiveCopying.PointerEncoding

/-! Public API tests for descending overlapping movement and signed pointer identity. -/

open Cslib.GarbageCollection.RecursiveCopying
open Cslib.GarbageCollection.RecursiveCopying.WordStaging

#print axioms move_word
#print axioms move_snapshot
#print axioms move_loop
#print axioms move_access_bounds
#print axioms new_cell_test
#print axioms preadjust_pointer
#print axioms staging_preserves
#print axioms staging_ram_bounds
#print axioms staging_int32_safe
#print axioms encodePtr_injective

-- The destination [-4, 0) overlaps the source [-6, -2); every copied word comes
-- from the initial source memory, including words overwritten by a later write.
example (m : Memory) : (move 4 m 0 (-2)).memory (-3) = m (-5) := by
  simpa using move_word 4 m 0 (-2) (by omega) 2 (by omega)

example (m : Memory) : (move 4 m 0 (-2)).memory (-5) = m (-5) := by
  exact move_frame 4 m 0 (-2) (-5) (by omega)

example (m : Memory) : (move 4 m 0 (-2)).a = -4 ∧ (move 4 m 0 (-2)).b = -6 := by
  simpa using move_frontiers 4 m 0 (-2)

example (a b : Nat) : encodePtr (.cell a) = encodePtr (.cell b) ↔ a = b := by
  simpa using encodePtr_eq_iff (.cell a) (.cell b)

example (s a : Nat) : encodePtr (.atom s) ≠ encodePtr (.cell a) := by
  intro same
  have impossible := encodePtr_injective same
  cases impossible

-- The scratch cell's two adjusted words land at the old mark after compaction.
example (m : Memory) (mark base count i : Nat) (order : mark ≤ base) (hi : i < count) :
    (move (2 * count) m (frontier mark) (frontier base)).memory (cellAddress (mark + i)) =
      m (cellAddress (base + i)) ∧
    (move (2 * count) m (frontier mark) (frontier base)).memory (cellAddress (mark + i) + 1) =
      m (cellAddress (base + i) + 1) := by
  exact move_scratch_fields count m mark base i order hi
