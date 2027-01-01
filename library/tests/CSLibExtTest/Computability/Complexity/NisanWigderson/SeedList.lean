/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.NisanWigderson.SeedList

open Cslib.Complexity.NisanWigderson

-- With two-bit masks, one true bit per block and blocks meeting in at most one point, the greedy
-- search on masks accepts the masks of `1` and `2` and rejects those of `0` and `3`.
example : SeedList.accMasks 2 1 1 = [[true, false], [false, true]] := by decide

-- With two true bits per block and disjoint blocks, only the mask of `3` is accepted: those of
-- `5` and `6` share a true bit with it.
example : SeedList.accMasks 3 2 0 = [[true, true, false]] := by decide

-- A mask selects the seed bits at its true positions, in increasing order.
example : SeedList.selectBits [false, true, true] [true, false, true] = [false, true] := by decide

-- The seed list has one row for each seed below `2 ^ d`.
example (α D : ℕ) (p : Polynomial ℕ) (x t : List Bool) :
    (seedList α D p x t).length = 2 ^ min (10 * Nat.log 2 t.length ^ 2 /
      (α * (Nat.log 2 x.length + 1)) + 1) (D * (Nat.log 2 x.length + 1)) := by
  simp [seedList]

-- Each row has at most `p n` entries, one per block used.
example (α D : ℕ) (p : Polynomial ℕ) (x t : List Bool) :
    ∀ row ∈ seedList α D p x t, row.length ≤ p.eval x.length := by
  intro row h
  simp only [seedList, List.mem_map] at h
  obtain ⟨z, _, rfl⟩ := h
  simp

-- With the zero polynomial every row is empty.
example (α D : ℕ) (x t : List Bool) : ∀ row ∈ seedList α D 0 x t, row = [] := by
  simp [seedList]
