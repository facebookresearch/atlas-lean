/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.NetworkCherryPicking

set_option autoImplicit false

/-!
# Checks for cherry picking on networks

Two networks on the taxa `10` and `11`, with root `0`:
- the cherry `cherryTree`: the root, a tree node `1` and the leaves;
- `oneReticulation`: tree nodes `1` and `2`, a reticulation `3` with parents `1` and `2`, the
  leaf `10` below `3` and the leaf `11` below `2`.

`oneReticulation` is a tree-child network with the reticulated cherry `(10, 11)` and reticulation
number `1`. Reducing `(10, 11)` turns it into the cherry; reducing `(10, 11)` again leaves the
one-leaf tree on `11`. The sequence `(10, 11) (10, 11)` is a tree-child sequence of weight `1`,
and the network displays the cherry, its tree without the arc from `2` to `3`.

`threeParents` has a reticulation `4` with the three parents `1`, `2` and `3`, so its reticulation
number is `2`. Reducing its reticulated cherry `(10, 11)` deletes the arc from `3` to `4`: the
reticulation keeps two parents and is not suppressed, while `3` is. Three reductions of
`(10, 11)` reduce it to the leaf `11`, a tree-child sequence of weight `2`. A vertex with three
children is not allowed in a network.

`twoReticulations` is a network that is not tree-child: the tree node `2` has the two
reticulations `4` and `5` as its children. The cherry displays the one-leaf tree on `11`: remove
the leaf `10` and suppress `1`.
-/

open Domains.Biology.Phylogenetics.NetworkCherryPicking

namespace DomainsTest.Biology.Phylogenetics.NetworkCherryPicking

/-- The cherry on the leaves `10` and `11`. -/
def cherryTree : Finset (ℕ × ℕ) := {(0, 1), (1, 10), (1, 11)}

/-- A network with one reticulation: `3` has the parents `1` and `2`. -/
def oneReticulation : Finset (ℕ × ℕ) := {(0, 1), (1, 2), (1, 3), (2, 3), (3, 10), (2, 11)}

/-- The cherry is a network on the taxa `10` and `11`. -/
example : IsNetwork 0 cherryTree ∧ leaves cherryTree = {10, 11} :=
  ⟨⟨⟨⟨fun v => v, by decide⟩, by decide, by decide, by decide⟩, by decide⟩, by decide⟩

/-- `oneReticulation` is a tree-child network on the taxa `10` and `11`. -/
example : IsNetwork 0 oneReticulation ∧ leaves oneReticulation = {10, 11} ∧
    IsTreeChild 0 oneReticulation :=
  ⟨⟨⟨⟨fun v => v, by decide⟩, by decide, by decide, by decide⟩, by decide⟩, by decide, by decide⟩

/-- Its reticulation number is `1`. -/
example : reticulationNumber oneReticulation = 1 := by decide

/-- `(10, 11)` is a reticulated cherry of `oneReticulation`, and a cherry of `cherryTree`. -/
example : IsReticulatedCherry oneReticulation 10 11 ∧ IsCherry cherryTree 10 11 := by decide

/-- `(11, 10)` is not a reducible pair of `oneReticulation`. -/
example : ¬ IsReticulatedCherry oneReticulation 11 10 ∧ ¬ IsCherry oneReticulation 11 10 := by
  decide

/-- Reducing the reticulated cherry `(10, 11)` gives the cherry. -/
example : reducePair oneReticulation 10 11 = cherryTree := by decide

/-- Reducing the cherry `(10, 11)` leaves the one-leaf tree on `11`. -/
example : reducePair cherryTree 10 11 = {(0, 11)} := by decide

/-- A pair that is not reducible leaves the network unchanged. -/
example : reducePair oneReticulation 11 10 = oneReticulation := by decide

/-- The sequence `(10, 11) (10, 11)` is a tree-child sequence of weight `1` on the two taxa, and
it reduces `oneReticulation` to the leaf `11`. -/
example : IsTreeChildSequence [((10 : ℕ), (11 : ℕ)), (10, 11)] ∧
    weight {10, 11} [((10 : ℕ), (11 : ℕ)), (10, 11)] = 1 ∧
    reduceSeq oneReticulation [(10, 11), (10, 11)] = {(0, 11)} := by
  decide

/-- The sequence `(10, 11) (11, 10)` is not a tree-child sequence: `10` is a first entry and then
a second entry. -/
example : ¬ IsTreeChildSequence [((10 : ℕ), (11 : ℕ)), (11, 10)] := by decide

/-- `oneReticulation` displays the cherry: delete the arc from `2` to `3`, then suppress `3` and
`2`. -/
example : Displays 0 oneReticulation cherryTree := by
  refine ⟨cherryTree, cherryTree, ?_,
    ⟨⟨⟨fun v => v, by decide⟩, by decide, by decide, by decide⟩, by decide⟩, rfl,
    Relation.ReflTransGen.refl, Equiv.refl ℕ, rfl, fun _ _ => rfl, by decide⟩
  let G₁ := oneReticulation.erase (2, 3)
  let G₂ := Phylogenetics.CherryCover.suppress G₁ 3
  have h₁ : SubnetworkStep 0 (leaves cherryTree) oneReticulation G₁ :=
    .deleteReticulationArc (by decide) (by decide)
  have h₂ : SubnetworkStep 0 (leaves cherryTree) G₁ G₂ :=
    .suppress (by decide) (by decide) (by decide)
  have h₃ : SubnetworkStep 0 (leaves cherryTree) G₂ (Phylogenetics.CherryCover.suppress G₂ 2) :=
    .suppress (by decide) (by decide) (by decide)
  have hend : Phylogenetics.CherryCover.suppress G₂ 2 = cherryTree := by decide
  have hchain := ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃
  rw [hend] at hchain
  exact hchain

/-- A network whose reticulation `4` has the three parents `1`, `2` and `3`. -/
def threeParents : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (3, 11), (4, 10)}

/-- `threeParents` is a tree-child network on the taxa `10` and `11`, with reticulation
number `2`. -/
example : IsNetwork 0 threeParents ∧ leaves threeParents = {10, 11} ∧
    IsTreeChild 0 threeParents ∧ reticulationNumber threeParents = 2 :=
  ⟨⟨⟨⟨fun v => v, by decide⟩, by decide, by decide, by decide⟩, by decide⟩, by decide, by decide,
    by decide⟩

/-- Reducing the reticulated cherry `(10, 11)` deletes the arc from `3` to `4` and suppresses `3`;
the reticulation `4` keeps the parents `1` and `2`, and the reticulation number drops to `1`. -/
example : reducePair threeParents 10 11 = {(0, 1), (1, 2), (1, 4), (2, 4), (2, 11), (4, 10)} ∧
    reticulationNumber (reducePair threeParents 10 11) = 1 := by
  decide

/-- Three reductions of `(10, 11)` reduce `threeParents` to the leaf `11`, a tree-child sequence
of weight `2`. -/
example : reduceSeq threeParents [(10, 11), (10, 11), (10, 11)] = {(0, 11)} ∧
    IsTreeChildSequence [((10 : ℕ), (11 : ℕ)), (10, 11), (10, 11)] ∧
    weight {10, 11} [((10 : ℕ), (11 : ℕ)), (10, 11), (10, 11)] = 2 := by
  decide

/-- A vertex with three children is not allowed in a network. -/
example : ¬ IsNetwork 0 ({(0, 1), (1, 10), (1, 11), (1, 12)} : Finset (ℕ × ℕ)) :=
  fun h => absurd (h.2 1 (by decide)) (by decide)

/-- A network in which the tree node `2` has two reticulations as its children. -/
def twoReticulations : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 10), (5, 11)}

/-- `twoReticulations` is a network on the taxa `10` and `11`, but not a tree-child one. -/
example : IsNetwork 0 twoReticulations ∧ leaves twoReticulations = {10, 11} ∧
    ¬ IsTreeChild 0 twoReticulations :=
  ⟨⟨⟨⟨fun v => v, by decide⟩, by decide, by decide, by decide⟩, by decide⟩, by decide, by decide⟩

/-- The cherry displays the one-leaf tree on `11`: remove the leaf `10`, then suppress `1`. -/
example : Displays 0 cherryTree {(0, 11)} := by
  refine ⟨{(0, 11)}, {(0, 11)}, ?_,
    ⟨⟨⟨fun v => v, by decide⟩, by decide, by decide, by decide⟩, by decide⟩, rfl,
    Relation.ReflTransGen.refl, Equiv.refl ℕ, rfl, fun _ _ => rfl, by decide⟩
  let G₁ := cherryTree.filter fun e => e.2 ≠ 10
  have h₁ : SubnetworkStep 0 (leaves ({(0, 11)} : Finset (ℕ × ℕ))) cherryTree G₁ :=
    .removeLeaf (by decide) (by decide) (by decide)
  have h₂ : SubnetworkStep 0 (leaves ({(0, 11)} : Finset (ℕ × ℕ))) G₁
      (Phylogenetics.CherryCover.suppress G₁ 1) :=
    .suppress (by decide) (by decide) (by decide)
  have hend : Phylogenetics.CherryCover.suppress G₁ 1 = {(0, 11)} := by decide
  have hchain := (Relation.ReflTransGen.single h₁).tail h₂
  rw [hend] at hchain
  exact hchain

end DomainsTest.Biology.Phylogenetics.NetworkCherryPicking
