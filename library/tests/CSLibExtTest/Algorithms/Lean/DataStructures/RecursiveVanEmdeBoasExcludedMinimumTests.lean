/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoasExcludedMinimum

/-!
# Tests for runs of recursive van Emde Boas trees with excluded minimum

Over the depth-one universe `Fin 4`, a node caches the minimum `0` and stores the key
`3 = 1 * 2 + 1` at position `1` of cluster `1`. Check the key coordinates, the key a deletion
promotes, the cluster test of a successor query and the node a deletion finishes with; build runs
that record one cluster or summary invocation; and read concrete answers of every run on a valid
tree off `recursiveTreeWithExcludedMinimum`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RecursiveVanEmdeBoasExcludedMinimumTests

open Cslib.Algorithms.Lean.VanEmdeBoas.ExcludedMinimum

/-- The clusters of the node below: only cluster `1` is nonempty, and it holds position `1`. -/
private def clusters : Key 0 → RecursiveVanEmdeBoas 0 :=
  fun i => if i = 1 then .leaf 1 1 else .empty

/-- The depth-one node representing `{0, 3}`: the minimum `0` is only cached, and the summary
holds the index `1` of the one nonempty cluster. -/
private def tree : RecursiveVanEmdeBoas 1 := .node 0 3 (.leaf 1 1) clusters

example : tree.contents = {0, 3} := by decide

example : (3 : Key 1).divNat = 1 ∧ (3 : Key 1).modNat = 1 ∧ (2 : Key 1).divNat = 1 ∧
    (2 : Key 1).modNat = 0 := by decide

-- Deleting the cached minimum promotes the least cluster key; another key is deleted itself.
-- With an empty summary nothing is promoted.
example : deletionKey (0 : Key 1) (.leaf 1 1) clusters 0 = some 3 ∧
    deletionKey (0 : Key 1) (.leaf 1 1) clusters 3 = some 3 ∧
    deletionKey (0 : Key 1) .empty (fun _ => .empty) 0 = none := by decide

-- A successor query enters its cluster only if the cluster's maximum is larger.
example : hasLarger (clusters 1) 0 = true ∧ hasLarger (clusters 1) 1 = false ∧
    hasLarger (clusters 0) 0 = false := by decide

-- Deleting `3` clears cluster `1` and the summary; the maximum falls back to the minimum.
example :
    (finishDelete (0 : Key 1) 3 3 3 .empty (Function.update clusters 1 .empty)).contents = {0} ∧
      (finishDelete (0 : Key 1) 3 3 3 .empty (Function.update clusters 1 .empty)).max? =
        some 0 := by
  decide

example : Legal .insert tree 1 ∧ Legal .delete tree 3 ∧ ¬ Legal .delete tree 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change (1 : Key 1) ∉ tree.contents
    decide
  · change (3 : Key 1) ∈ tree.contents
    decide
  · change (1 : Key 1) ∉ tree.contents
    decide

-- `Correct` rejects a wrong answer, and an answer of another query.
example : ¬ Correct .member tree 3 (.member false) := by
  change ¬ (false = true ↔ (3 : Key 1) ∈ tree.contents)
  decide

example : ¬ Correct .member tree 3 (.successor none) := fun h => h

-- Membership of `3` recurses into cluster `1` at position `1`: one cluster invocation.
example : Runs .member tree 3 (.member true) [.cluster 1] :=
  .memberCluster (by decide) (.leaf .member 1 1 1)

-- The successor of `1` finds nothing larger in cluster `0` and asks the summary for the next
-- nonempty cluster, `1`, whose minimum gives `3`: one summary invocation.
example : Runs .successor tree 1 (.successor (some 3)) [.summary] :=
  .successorSummary (out := some 1) (by decide) (by decide) (.leaf .successor 1 1 0)

-- Inserting `2` sends it to the nonempty cluster `1` alone; inserting `1` makes cluster `0` a
-- singleton locally and records only the summary invocation.
example : ∃ t', Runs .insert tree 2 (.updated t') [.cluster 1] :=
  ⟨_, .insertCluster (fun h => by cases h) (.leaf .insert 1 1 0)⟩

example : ∃ t', Runs .insert tree 1 (.updated t') [.summary] :=
  ⟨_, .insertEmptyCluster rfl (.leaf .insert 1 1 0)⟩

-- Deleting `3`, the only key of cluster `1`, clears that cluster locally and records only the
-- summary invocation.
example : ∃ t', Runs .delete tree 3 (.updated t') [.summary] :=
  ⟨_, .deleteSingletonCluster (by decide) (y := 3) (by decide) (by decide)
    (.deleteSingleton (.leaf 1 1) 1 (by decide))⟩

-- On every valid depth-one tree representing `{0, 3}`, every successor run at `1` answers `3`.
example (t : RecursiveVanEmdeBoas 1) (hv : t.Valid) (hs : t.contents = {0, 3})
    (out : Option (Key 1)) (calls : List Destination)
    (h : Runs .successor t 1 (.successor out) calls) : out = some 3 ∧ calls.length ≤ 1 := by
  obtain ⟨⟨-, hsome⟩, hlen⟩ :=
    (recursiveTreeWithExcludedMinimum.2.2 1 t .successor 1 hv trivial).2 _ _ h
  refine ⟨(hsome 3).2 ⟨by simp [hs], by decide, fun z hz hz1 => ?_⟩, hlen⟩
  rw [hs] at hz
  revert z
  decide

-- Deleting `3` from such a tree has a run, and every run returns a valid tree representing `{0}`.
example (t : RecursiveVanEmdeBoas 1) (hv : t.Valid) (hs : t.contents = {0, 3}) :
    (∃ (a : Answer 1) (calls : List Destination), Runs .delete t 3 a calls) ∧
      ∀ (a : Answer 1) (calls : List Destination), Runs .delete t 3 a calls →
        ∃ t', a = .updated t' ∧ t'.Valid ∧ t'.contents = {0} := by
  have hl : Legal .delete t 3 := by
    change (3 : Key 1) ∈ t.contents
    simp [hs]
  obtain ⟨hex, hcor⟩ := recursiveTreeWithExcludedMinimum.2.2 1 t .delete 3 hv hl
  refine ⟨hex, fun a calls hrun => ?_⟩
  obtain ⟨hc, -⟩ := hcor a calls hrun
  cases a with
  | updated t' =>
    obtain ⟨hv', hs'⟩ := hc
    exact ⟨t', rfl, hv', by rw [hs', hs]; decide⟩
  | member _ => exact hc.elim
  | successor _ => exact hc.elim

end Cslib.Algorithms.Lean.RecursiveVanEmdeBoasExcludedMinimumTests
