/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SetFamily.OverlapUnionBound

open Finset Finset.OverlapBound

-- Three labelled copies sharing two elements: six incidences, six pair overlaps,
-- and equality in m² ≤ u(m + 2p). Deduplicating the family would give the wrong test.
private def repeated : List (Finset ℕ) := [{1, 2}, {1, 2}, {1, 2}]

example : pairOverlap repeated = 6 := by decide
example : (repeated.map card).sum ^ 2 = (repeated.toFinset.biUnion id).card *
    ((repeated.map card).sum + 2 * pairOverlap repeated) := by decide

-- Zero overlap gives the full sum as a lower bound, without dividing by C.
example : (([{0}, {1, 2}] : List (Finset ℕ)).map card).sum ≤ 3 := by decide
example (A : List (Finset ℕ)) (h : pairOverlap A = 0) :
    (A.map card).sum ≤ (A.toFinset.biUnion id).card := by
  simpa using (mass_le_of_overlap_le A 0 (by simp [h])).1
