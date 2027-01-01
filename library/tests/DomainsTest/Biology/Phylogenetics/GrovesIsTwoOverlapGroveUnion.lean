/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GrovesIsTwoOverlapGroveUnion

/-!
# Tests for unions of 2-overlap groves

The examples state the closure property `GroveUnionClosed` for 2-overlap groves, join two
families through their common member, and check that a common taxon alone does not suffice.
-/

open Domains.Biology.Phylogenetics.Groves

example {α : Type*} [DecidableEq α] : GroveUnionClosed (IsTwoOverlapGrove (α := α)) :=
  groveUnionClosed_iff.mpr fun _ _ hA hB h => hA.union hB h

private theorem isTwoOverlapGrove_pair {X Y : Finset ℕ} (h : 2 ≤ (X ∩ Y).card) :
    IsTwoOverlapGrove ({X, Y} : Finset (Finset ℕ)) := by
  rw [isTwoOverlapGrove_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨X, by simp⟩, fun ⟨Z, hZ⟩ => ?_⟩
  by_cases hXZ : X = Z
  · subst hXZ
    rfl
  · obtain rfl : Z = Y := by simpa [Ne.symm hXZ] using hZ
    exact (twoOverlapGraph_adj.mpr ⟨by simpa using hXZ, h⟩).reachable

-- `{1,2,3}` and `{3,4,5}` have one common taxon, so they are not adjacent in the 2-overlap graph
-- of the union, which is connected through the common member `{2,3,4}`.
example :
    let A : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}}
    let B : Finset (Finset ℕ) := {{2, 3, 4}, {3, 4, 5}}
    ¬ (twoOverlapGraph (A ∪ B)).Adj ⟨{1, 2, 3}, by decide⟩ ⟨{3, 4, 5}, by decide⟩ ∧
      IsTwoOverlapGrove (A ∪ B) := by
  refine ⟨?_, (isTwoOverlapGrove_pair (by decide)).union (isTwoOverlapGrove_pair (by decide))
    (by decide)⟩
  rw [twoOverlapGraph_adj]
  decide

-- The one-member families of `{1,2,3}` and `{3,4,5}` have the taxon `3` in common but no member.
example :
    let A : Finset (Finset ℕ) := {{1, 2, 3}}
    let B : Finset (Finset ℕ) := {{3, 4, 5}}
    IsTwoOverlapGrove A ∧ IsTwoOverlapGrove B ∧ A ∩ B = ∅ ∧ ¬ IsTwoOverlapGrove (A ∪ B) := by
  refine ⟨by simpa using isTwoOverlapGrove_pair (X := {1, 2, 3}) (Y := {1, 2, 3}) (by decide),
    by simpa using isTwoOverlapGrove_pair (X := {3, 4, 5}) (Y := {3, 4, 5}) (by decide),
    by decide, fun h => ?_⟩
  obtain ⟨Z, hZ⟩ := ((isTwoOverlapGrove_iff.mp h).preconnected ⟨{1, 2, 3}, by decide⟩
    ⟨{3, 4, 5}, by decide⟩).nonempty_neighborSet_left (by decide)
  rw [SimpleGraph.mem_neighborSet, twoOverlapGraph_adj] at hZ
  revert Z
  decide
