/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoasPredecessor

/-!
# Tests for the strict predecessor in recursive van Emde Boas trees

Check the empty tree and leaves, the cached maximum, the recursive branch into the query's
cluster, the summary branch, and the fallback to the cached minimum, which no cluster stores.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RecursiveVanEmdeBoasPredecessorTests

open RecursiveVanEmdeBoas

example : (empty : RecursiveVanEmdeBoas 0).predecessor 1 = none ∧
    (empty : RecursiveVanEmdeBoas 2).predecessor 15 = none := by decide

-- Leaves: both extrema, a singleton, and a query at the minimum.
example : (.leaf 0 1 : RecursiveVanEmdeBoas 0).predecessor 1 = some 0 ∧
    (.leaf 0 1 : RecursiveVanEmdeBoas 0).predecessor 0 = none ∧
    (.leaf 1 1 : RecursiveVanEmdeBoas 0).predecessor 1 = none ∧
    (.leaf 0 0 : RecursiveVanEmdeBoas 0).predecessor 1 = some 0 := by decide

-- Keys 0, 2 and 3 over a universe of 4: 0 is the cached minimum, and cluster 1 holds 0 and 1.
private def sameCluster : RecursiveVanEmdeBoas 1 := insert 2 (insert 0 (singletonTree 3))

example : sameCluster.predecessor 3 = some 2 ∧ sameCluster.predecessor 2 = some 0 ∧
    sameCluster.predecessor 1 = some 0 ∧ sameCluster.predecessor 0 = none := by decide

-- A tree over 16 keys with a positive-depth summary. Key 1 is the cached minimum, outside all
-- clusters; keys 5 and 10 occupy clusters 1 and 2.
private def threeKeys : RecursiveVanEmdeBoas 2 := insert 5 (insert 1 (insert 10 empty))

-- The cached-maximum shortcut (queries 15 and 11, both above the maximum 10), the summary branch
-- to cluster 1, and the summary's `none` falling back to the cached minimum.
example : threeKeys.predecessor 15 = some 10 ∧ threeKeys.predecessor 11 = some 10 ∧
    threeKeys.predecessor 10 = some 5 ∧ threeKeys.predecessor 8 = some 5 ∧
    threeKeys.predecessor 5 = some 1 ∧ threeKeys.predecessor 2 = some 1 ∧
    threeKeys.predecessor 1 = none ∧ threeKeys.predecessor 0 = none := by decide

-- Key 15 raises the cached maximum, so query 11 no longer takes the shortcut: its low half is 3,
-- and cluster 2 has cached minimum 2 below it, so the query recurses into cluster 2.
private def fourKeys : RecursiveVanEmdeBoas 2 := insert 15 threeKeys

example : fourKeys.max? = some 15 ∧ fourKeys.predecessor 11 = some 10 := by decide

-- Against the represented set: every query returns the greatest smaller key, or `none` when
-- there is none.
example : ∀ x : Fin (universeSize 2),
    (threeKeys.predecessor x = none ↔ ∀ z ∈ threeKeys.contents, x ≤ z) ∧
    ∀ y, threeKeys.predecessor x = some y ↔
      y ∈ threeKeys.contents ∧ y < x ∧ ∀ z ∈ threeKeys.contents, z < x → z ≤ y := by
  decide

end Cslib.Algorithms.Lean.RecursiveVanEmdeBoasPredecessorTests
