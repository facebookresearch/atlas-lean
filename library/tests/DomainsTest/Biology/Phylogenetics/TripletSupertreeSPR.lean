/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.TripletSupertreeSPR

/-!
# Tests for the score change of a subtree prune and regraft

The taxa are `Fin 4`. The tests compute displayed triplets, prunes and regrafts above a disjoint
vertex, the parent, an ancestor and the root, scores and triplet sums, apply the binary score
change and the comparison of two regraft points to a four-taxon caterpillar with a profile of two
input trees, one of them on three taxa, and check that the score change of the binary statement
differs from the triplet sums for a tree whose root has three children.
-/

namespace DomainsTest.Biology.Phylogenetics.TripletSupertreeSPR

open Domains.Biology.Phylogenetics.TripletSupertreeSPR
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)

/-- The tree `(v, (y, z), w)` with `v = 0`, `y = 1`, `z = 2` and `w = 3`: its root has the three
children `v`, `w` and the parent of `y` and `z`. -/
private def threeChildRoot : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {1, 2}, Finset.univ}

/-- The caterpillar `(((0, 1), 2), 3)`. -/
private def caterpillar : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, Finset.univ}

/-- The tree `((0, 2), 1)` on the three taxa `0`, `1`, `2`. -/
private def onThreeTaxa : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {0, 2}, {0, 1, 2}}

/-- The tree `((0, 3), (1, 2))` on the four taxa. -/
private def twoCherries : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 3}, {1, 2}, Finset.univ}

/-- A profile of two input trees: `((0, 2), 1)` on three taxa and `((0, 3), (1, 2))`. -/
private def profile (i : Fin 2) : Finset (Finset (Fin 4)) :=
  if i = 0 then onThreeTaxa else twoCherries

-- The cluster `{0, 1, 2}` contains `0` and `2` but not `3`; `02|3` is not counted, as `3` is not
-- a leaf of this tree.
/-- The tree `((0, 2), 1)` on the taxa `0`, `1`, `2` displays only the triplet `02|1`. -/
example : displayedTriplets onThreeTaxa = {(0, 2, 1)} := by
  decide

/-- The displayed triplets of `(v, (y, z), w)` are `yz|v` and `yz|w`. -/
example : displayedTriplets threeChildRoot = {(1, 2, 0), (1, 2, 3)} := by
  decide

/-- Pruning `v = 0` from `(v, (y, z), w)` and regrafting it above `y = 1` gives
`(((v, y), z), w)`, which is the caterpillar. -/
example : pruneRegraft threeChildRoot {0} {1} = caterpillar := by
  decide

/-- Pruning `2` from the caterpillar `(((0, 1), 2), 3)` and regrafting it above its parent
`{0, 1, 2}` gives the caterpillar back. -/
example : pruneRegraft caterpillar {2} {0, 1, 2} = caterpillar := by
  decide

/-- Pruning `1` from the caterpillar `(((0, 1), 2), 3)` and regrafting it above its grandparent
`{0, 1, 2}` gives the tree `(((0, 2), 1), 3)`. -/
example : pruneRegraft caterpillar {1} {0, 1, 2} =
    {{0}, {1}, {2}, {3}, {0, 2}, {0, 1, 2}, Finset.univ} := by
  decide

/-- Pruning `0` from the caterpillar `(((0, 1), 2), 3)` and regrafting it above the root gives the
tree `(((1, 2), 3), 0)`. -/
example : pruneRegraft caterpillar {0} Finset.univ =
    {{0}, {1}, {2}, {3}, {1, 2}, {1, 2, 3}, Finset.univ} := by
  decide

-- `y` and `z` are the children of `{y, z}`, and `{y, z}` and `v` are children of the root.
/-- `(v, (y, z), w)` is a hierarchy on the four taxa with the immediate triplet `yz ⋈ v`. -/
example :
    IsHierarchy Finset.univ threeChildRoot ∧ IsImmediateTriplet threeChildRoot {1} {2} {0} := by
  refine ⟨by unfold IsHierarchy; decide, Finset.univ, by decide, {1, 2}, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

-- In `(v, (y, z), w)` the parent of `v` has the third child `w`. Against the single input tree
-- `(((v, y), z), w)`, regrafting `v` above `y` raises the score from 1 to 4, while
-- `σ(vy|z) - σ(yz|v) = 1 - 0`.
/-- Regrafting `v = 0` above `y = 1` in `(v, (y, z), w)` changes the score against the single
input tree `(((v, y), z), w)` by `3`, while the triplet sums give `σ(vy|z) - σ(yz|v) = 1`. -/
example :
    (supertreeTripletScore (fun _ : Fin 1 => caterpillar) (pruneRegraft threeChildRoot {0} {1}) :
        ℤ) - supertreeTripletScore (fun _ : Fin 1 => caterpillar) threeChildRoot = 3 ∧
      (tripletSum (fun _ : Fin 1 => caterpillar) {0} {1} {2} : ℤ) -
        tripletSum (fun _ : Fin 1 => caterpillar) {1} {2} {0} = 1 := by
  decide

/-- The caterpillar `(((0, 1), 2), 3)` is a binary hierarchy with the immediate triplet
`01 ⋈ 2`. -/
private theorem caterpillar_spec :
    IsBinaryHierarchy Finset.univ caterpillar ∧ IsImmediateTriplet caterpillar {0} {1} {2} := by
  refine ⟨?_, {0, 1, 2}, by decide, {0, 1}, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro C hC _
    simp only [caterpillar, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at *
    · exact ⟨{0}, by decide, {1}, by decide, by decide, by decide⟩
    · exact ⟨{0, 1}, by decide, {2}, by decide, by decide, by decide⟩
    · exact ⟨{0, 1, 2}, by decide, {3}, by decide, by decide, by decide⟩

-- By the binary score change, the change is `σ(20|1) - σ(01|2)`.
/-- For the binary caterpillar and the profile of `((0, 2), 1)` and `((0, 3), (1, 2))`,
regrafting `2` above `0` changes the score by `1`. -/
example :
    (supertreeTripletScore profile (pruneRegraft caterpillar {2} {0}) : ℤ) -
        supertreeTripletScore profile caterpillar = 1 := by
  rw [supertreeTripletScore_pruneRegraft_sub_of_isBinaryHierarchy profile caterpillar_spec.1
    caterpillar_spec.2]
  decide

-- By the comparison of the two regraft points, the difference is `σ(30|1) - σ(01|3)`.
/-- For the caterpillar and the same profile, regrafting `3` above `0` gives a score larger by `1`
than regrafting it above `{0, 1}`. -/
example :
    (supertreeTripletScore profile (pruneRegraft caterpillar {3} {0}) : ℤ) -
        supertreeTripletScore profile (pruneRegraft caterpillar {3} ({0} ∪ {1})) = 1 := by
  rw [supertreeTripletScore_pruneRegraft_sub_pruneRegraft profile
    (Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.isHierarchy caterpillar_spec.1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

end DomainsTest.Biology.Phylogenetics.TripletSupertreeSPR
