/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoasRecursionDepth

/-!
# Tests for the recursion depth of recursive van Emde Boas trees

Over the depth-one universe `Fin 4`, a node caches the minimum `0` and stores the key
`3 = 1 * 2 + 1` at position `1` of cluster `1`. Build counted runs with one and two invocations
and a charged run, check the closed form $\log_2 \log_2 u_d = d$ at small depths, and read the
bound of two invocations and the cached minimum off `vanEmdeBoasRecursionDepth`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RecursiveVanEmdeBoasRecursionDepthTests

open Cslib.Algorithms.Lean.VanEmdeBoas.ExcludedMinimum
open Cslib.Algorithms.Lean.RecursiveVanEmdeBoas (universeSize)

/-- The clusters of the node below: only cluster `1` is nonempty, and it holds position `1`. -/
private def clusters : Key 0 → RecursiveVanEmdeBoas 0 :=
  fun i => if i = 1 then .leaf 1 1 else .empty

/-- The depth-one node representing `{0, 3}`. -/
private def tree : RecursiveVanEmdeBoas 1 := .node 0 3 (.leaf 1 1) clusters

-- The universe sizes `2`, `4` and `16` have iterated binary logarithms `0`, `1` and `2`.
example : Nat.log 2 (Nat.log 2 (universeSize 0)) = 0 ∧
    Nat.log 2 (Nat.log 2 (universeSize 1)) = 1 ∧
    Nat.log 2 (Nat.log 2 (universeSize 2)) = 2 :=
  ⟨(vanEmdeBoasRecursionDepth 0).1, (vanEmdeBoasRecursionDepth 1).1,
    (vanEmdeBoasRecursionDepth 2).1⟩

-- Membership of the cached minimum stops at the top: one invocation.
example : CountedRuns .member tree 0 (.member true) [] 1 :=
  .memberMin 0 3 (.leaf 1 1) clusters

-- Membership of `3` recurses into cluster `1`, a leaf: two invocations.
example : CountedRuns .member tree 3 (.member true) [.cluster 1] 2 :=
  .memberCluster (by decide) (.leaf .member 1 1 1)

-- Charging three units to each invocation, the same membership run is charged six units.
example : ChargedRuns (fun _ _ _ _ => 3) .member tree 3 (.member true) [.cluster 1] 6 :=
  .memberCluster (by decide) (.leaf .member 1 1 1)

-- Deleting `3` clears its singleton cluster locally and deletes `1` from the summary, a leaf:
-- two invocations.
example : ∃ t', CountedRuns .delete tree 3 (.updated t') [.summary] 2 :=
  ⟨_, .deleteSingletonCluster (by decide) (y := 3) (by decide) (by decide)
    (.deleteSingleton (.leaf 1 1) 1 (by decide))⟩

-- On the empty tree every query is one invocation, at every depth.
example (d : Nat) (x : Key d) : CountedRuns .successor .empty x (.successor none) [] 1 :=
  .empty .successor x

-- Every counted successor run on a valid depth-one tree makes at most two invocations.
example (t : RecursiveVanEmdeBoas 1) (hv : t.Valid) (x : Key 1) (out : Option (Key 1))
    (calls : List Destination) (n : Nat) (h : CountedRuns .successor t x (.successor out) calls n) :
    n ≤ 2 := by
  have :=
    ((vanEmdeBoasRecursionDepth 1).2.2 t .successor x (fun h => nomatch h) hv trivial).1.2 _ _ _ h
  have hlog := (vanEmdeBoasRecursionDepth 1).1
  omega

-- The cached minimum `0` of the valid leaf representing `{0, 1}` is its least key, and the
-- empty tree, whose cached minimum is `none`, represents no key.
example : ∀ y ∈ (RecursiveVanEmdeBoas.leaf 0 1).contents, (0 : Key 0) ≤ y := by
  have hv : (RecursiveVanEmdeBoas.leaf 0 1).Valid := show (0 : Fin 2) ≤ 1 by decide
  exact (((vanEmdeBoasRecursionDepth 0).2.1 _ hv).1 0 |>.1 rfl).2

example (d : Nat) : (RecursiveVanEmdeBoas.empty : RecursiveVanEmdeBoas d).contents = ∅ :=
  ((vanEmdeBoasRecursionDepth d).2.1 .empty trivial).2.1 rfl

end Cslib.Algorithms.Lean.RecursiveVanEmdeBoasRecursionDepthTests
