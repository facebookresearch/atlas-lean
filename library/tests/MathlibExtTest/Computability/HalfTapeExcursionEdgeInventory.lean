/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.HalfTapeExcursionEdgeInventory
public meta import MathlibExt.Computability.HalfTapeExcursionEdgeInventory

open EdgeTrips Exc
private def route := trip (trip done done) (trip done done)
#guard scan 0 0 (moves route) == (0,2,2)
#guard scan 1 0 (moves route) == (0,1,1)
#guard scan 2 0 (moves route) == (0,0,0)
#guard traffic route 0 == 2
#guard traffic route 1 == 1
#guard traffic route 2 == 0

-- The construction realizes the inventory `[2, 1]`, read back through `scan`.
example : ∃ r : Exc, (∀ i, scan i 0 (moves r) = (0, [2, 1][i]?.getD 0, [2, 1][i]?.getD 0)) ∧
    (moves r).length = 6 := by
  obtain ⟨-, -, r, hr, hl⟩ := inventory .done [2, 1] (by simp)
  refine ⟨r, fun i => ?_, by simpa using hl⟩
  rw [(inventory r [] (by simp)).1 i, hr i]

-- The empty inventory is realized by an excursion with no moves.
example : ∃ r : Exc, (∀ i, traffic r i = 0) ∧ (moves r).length = 0 := by
  obtain ⟨-, -, r, hr, hl⟩ := inventory .done [] (by simp)
  exact ⟨r, fun i => by simpa using hr i, by simpa using hl⟩
