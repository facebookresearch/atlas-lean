/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SiblingPartition
import all CSLibExt.Bioinformatics.Phylogenetics.SiblingPartition

/-!
# Tests for sibling-set partitions of rooted phylogenetic trees

* The tree `((0, 1), (2, 3))`: its labelling order, a rejected order, and its sibling-set
  partition `{0, 1}, {2, 3}, {4, 5}` of `{0, …, 5}`.
* A tree on six leaves where the cluster `{4, 5}` is labelled before `{0, 1, 2, 3}`: its children
  carry the lower label `4` although `{0, 1, 2, 3}` has the smaller least leaf. Read back from
  the partition, the greedy block order gives the same order.
* The three binary trees on three leaves give the three perfect matchings of `{0, 1, 2, 3}`, as
  many as `3!! = 3`; the star tree on three leaves gives the one-block partition.
* The forest with the two cherries `(0, 1)` and `(2, 3)` gives `{0, 1}, {2, 3}, {4}`; the trivial
  forest on three leaves gives the all-singleton partition of `{0, 1, 2}` under the sibling-set
  map and the all-singleton partition of `{0, 1}` under the forest correspondence.
* The forest that Example 6.6 of Francis and Jarvis, *Brauer and partition diagram models for
  phylogenetic trees and forests* (arXiv:2111.15225v3), builds from a partition, with every label
  lowered by one: an isolated leaf, a tree with a labelled root and a tree with the unlabelled
  root give back that partition, and the greedy block order is the order of its construction.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Phylogenetics.SiblingPartition

open Cslib.Bioinformatics.Phylogenetics.SiblingPartition
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)

/-! ### The tree `((0, 1), (2, 3))` -/

/-- The clusters of the tree `((0, 1), (2, 3))`. -/
private def twoCherriesTree : Finset (Finset ℕ) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, {0, 1, 2, 3}}

private theorem twoCherriesTree_isHierarchy : IsHierarchy (Finset.range 4) twoCherriesTree := by
  unfold IsHierarchy
  decide

private theorem twoCherriesTree_isForest :
    IsPhylogeneticForest (Finset.range 4) twoCherriesTree :=
  isPhylogeneticForest_of_isHierarchy twoCherriesTree_isHierarchy

example : childClusters twoCherriesTree {0, 1, 2, 3} = {{0, 1}, {2, 3}} := by decide

/-- `{0, 1}` has the lowest child, then `{2, 3}`; the root comes last. -/
private theorem twoCherriesTree_order :
    IsLabellingOrder 4 twoCherriesTree [{0, 1}, {2, 3}, {0, 1, 2, 3}] := by
  refine ⟨by decide, fun C => ?_, ?_⟩
  · have h : (twoCherriesTree.filter fun C => 1 < C.card) =
        [({0, 1} : Finset ℕ), {2, 3}, {0, 1, 2, 3}].toFinset := by decide
    rw [← List.mem_toFinset, ← h, Finset.mem_filter]
  · unfold IsGreedyOrder
    decide

/-- Labelling `{2, 3}` first breaks the rule: `{0, 1}` has the lower child. -/
example : ¬IsLabellingOrder 4 twoCherriesTree [{2, 3}, {0, 1}, {0, 1, 2, 3}] := by
  rintro ⟨-, -, h⟩
  revert h
  unfold IsGreedyOrder
  decide

example : labellingOrder 4 twoCherriesTree = [{0, 1}, {2, 3}, {0, 1, 2, 3}] :=
  labellingOrder_eq twoCherriesTree_order

/-- The sibling-set partition of `((0, 1), (2, 3))` is `{0, 1}, {2, 3}, {4, 5}`: the root's
children are labelled `4` and `5`. -/
example : (siblingPartition 4 twoCherriesTree).1 = 6 ∧
    (siblingPartition 4 twoCherriesTree).2.parts = {{0, 1}, {2, 3}, {4, 5}} := by
  refine ⟨?_, ?_⟩
  · rw [siblingPartition_fst twoCherriesTree_isForest, labellingOrder_eq twoCherriesTree_order]
    rfl
  · rw [siblingPartition_parts twoCherriesTree_isForest, labellingOrder_eq twoCherriesTree_order]
    decide

/-! ### The lowest labelled child decides, not the least leaf -/

/-- The clusters of the tree `(((0, 1), (2, 3)), (4, 5))`. -/
private def sixLeafTree : Finset (Finset ℕ) :=
  {{0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {4, 5}, {0, 1, 2, 3}, {0, 1, 2, 3, 4, 5}}

/-- After `{0, 1}` (label `6`) and `{2, 3}` (label `7`), both `{4, 5}` (children `4, 5`) and
`{0, 1, 2, 3}` (children `6, 7`) are available: `{4, 5}` gets `8`. -/
private theorem sixLeafTree_order :
    IsLabellingOrder 6 sixLeafTree [{0, 1}, {2, 3}, {4, 5}, {0, 1, 2, 3}, {0, 1, 2, 3, 4, 5}] := by
  refine ⟨by decide, fun C => ?_, ?_⟩
  · have h : (sixLeafTree.filter fun C => 1 < C.card) =
        [({0, 1} : Finset ℕ), {2, 3}, {4, 5}, {0, 1, 2, 3}, {0, 1, 2, 3, 4, 5}].toFinset := by
      decide
    rw [← List.mem_toFinset, ← h, Finset.mem_filter]
  · unfold IsGreedyOrder
    decide

/-- Labelling `{0, 1, 2, 3}` before `{4, 5}`, by least leaf, breaks the rule. -/
example : ¬IsLabellingOrder 6 sixLeafTree
    [{0, 1}, {2, 3}, {0, 1, 2, 3}, {4, 5}, {0, 1, 2, 3, 4, 5}] := by
  rintro ⟨-, -, h⟩
  revert h
  unfold IsGreedyOrder
  decide

example : siblingBlocks 6 sixLeafTree [{0, 1}, {2, 3}, {4, 5}, {0, 1, 2, 3}, {0, 1, 2, 3, 4, 5}] =
    {{0, 1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}} := by
  decide

/-- Read back from the partition: from `6`, the greedy order of the blocks takes `{4, 5}` at the
third step, before `{6, 7}`, so `{4, 5}` is the vertex `8` and `{6, 7}` the vertex `9`. -/
example : IsGreedyOrder 6 [{0, 1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}] := by
  unfold IsGreedyOrder
  decide

example : ¬IsGreedyOrder 6 [{0, 1}, {2, 3}, {6, 7}, {4, 5}, {8, 9}] := by
  unfold IsGreedyOrder
  decide

/-! ### Binary trees on three leaves and perfect matchings of `{0, 1, 2, 3}` -/

/-- The three binary trees on `{0, 1, 2}` give the three perfect matchings of `{0, 1, 2, 3}`:
the cherry gets the label `3`, which the root pairs with the remaining leaf. -/
example :
    siblingBlocks 3 {{0}, {1}, {2}, {0, 1}, {0, 1, 2}} [{0, 1}, {0, 1, 2}] = {{0, 1}, {2, 3}} ∧
    siblingBlocks 3 {{0}, {1}, {2}, {0, 2}, {0, 1, 2}} [{0, 2}, {0, 1, 2}] = {{0, 2}, {1, 3}} ∧
    siblingBlocks 3 {{0}, {1}, {2}, {1, 2}, {0, 1, 2}} [{1, 2}, {0, 1, 2}] = {{1, 2}, {0, 3}} := by
  decide

example : IsBinaryHierarchy (Finset.range 3) {{0}, {1}, {2}, {0, 2}, {0, 1, 2}} := by
  unfold IsBinaryHierarchy
  decide

/-- The perfect matchings of `{0, 1, 2, 3}` are `3!! = 3`, and so are the binary trees on three
leaves. -/
example : Nat.card {π : Finpartition (Finset.range 4) // ∀ B ∈ π.parts, B.card = 2} = 3 ∧
    Nat.card {H : Finset (Finset ℕ) // IsBinaryHierarchy (Finset.range 3) H} = 3 := by
  obtain ⟨h1, h2⟩ := siblingPartition_bijOn_setPartitions.2.2.2.2.2.2.2.1 3 (by norm_num)
  exact ⟨h2, h1⟩

/-- The star tree on three leaves gives the one-block partition of `{0, 1, 2}`. -/
example : siblingBlocks 3 {{0}, {1}, {2}, {0, 1, 2}} [{0, 1, 2}] = {{0, 1, 2}} := by decide

/-! ### Forests -/

/-- The clusters of the forest of the two cherries `(0, 1)` and `(2, 3)`. -/
private def twoCherriesForest : Finset (Finset ℕ) := {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}}

/-- The clusters of the forest `{(0, (2, 3, 5)), 4, (8, (1, (6, 7)))}` on nine leaves. -/
private def exampleForest : Finset (Finset ℕ) :=
  {{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {2, 3, 5}, {0, 2, 3, 5}, {6, 7}, {1, 6, 7},
    {1, 6, 7, 8}}

/-- Both families are forests: nonempty clusters, every singleton, nested or disjoint. -/
private theorem forests_isForest : IsPhylogeneticForest (Finset.range 4) twoCherriesForest ∧
    IsPhylogeneticForest (Finset.range 9) exampleForest := by
  unfold IsPhylogeneticForest
  decide

private theorem twoCherriesForest_isForest :
    IsPhylogeneticForest (Finset.range 4) twoCherriesForest :=
  forests_isForest.1

private theorem twoCherriesForest_order :
    IsLabellingOrder 4 twoCherriesForest [{0, 1}, {2, 3}] := by
  refine ⟨by decide, fun C => ?_, ?_⟩
  · have h : (twoCherriesForest.filter fun C => 1 < C.card) =
        [({0, 1} : Finset ℕ), {2, 3}].toFinset := by decide
    rw [← List.mem_toFinset, ← h, Finset.mem_filter]
  · unfold IsGreedyOrder
    decide

/-- The root `{0, 1}` is labelled `4` and becomes the singleton block `{4}`; the root `{2, 3}`
stays unlabelled. The partition of `{0, …, 4}` has two blocks of size two, and
`5 - 2 + 1 = 4` leaves. -/
example : (siblingPartition 4 twoCherriesForest).1 = 5 ∧
    (siblingPartition 4 twoCherriesForest).2.parts = {{0, 1}, {2, 3}, {4}} := by
  refine ⟨?_, ?_⟩
  · rw [siblingPartition_fst twoCherriesForest_isForest,
      labellingOrder_eq twoCherriesForest_order]
    rfl
  · rw [siblingPartition_parts twoCherriesForest_isForest,
      labellingOrder_eq twoCherriesForest_order]
    decide

/-- The trivial forest on three leaves: the sibling-set map gives the all-singleton partition of
`{0, 1, 2}`, the forest correspondence the all-singleton partition of `{0, 1}`. -/
example :
    siblingPartition 3 {{0}, {1}, {2}} = ⟨3, ⊥⟩ ∧ forestPartition 3 {{0}, {1}, {2}} = ⟨2, ⊥⟩ := by
  have h : ({{0}, {1}, {2}} : Finset (Finset ℕ)) = (Finset.range 3).image fun x => {x} := by
    decide
  refine ⟨h ▸ (siblingPartition_bijOn_setPartitions.2.2.2.2.2.2.2.2.2.1 3).1, ?_⟩
  exact forestPartition_of_trivial (by decide)

/-! ### A forest with an isolated leaf and a labelled root -/

private theorem exampleForest_isForest : IsPhylogeneticForest (Finset.range 9) exampleForest :=
  forests_isForest.2

/-- `{2, 3, 5}` gets `9`, then `{0, 2, 3, 5}` (child `0`) gets `10` before `{6, 7}` (child `6`),
then `{6, 7}` gets `11` and `{1, 6, 7}` gets `12`; the root `{1, 6, 7, 8}` stays unlabelled. -/
private theorem exampleForest_order : IsLabellingOrder 9 exampleForest
    [{2, 3, 5}, {0, 2, 3, 5}, {6, 7}, {1, 6, 7}, {1, 6, 7, 8}] := by
  refine ⟨by decide, fun C => ?_, ?_⟩
  · have h : (exampleForest.filter fun C => 1 < C.card) =
        [({2, 3, 5} : Finset ℕ), {0, 2, 3, 5}, {6, 7}, {1, 6, 7}, {1, 6, 7, 8}].toFinset := by
      decide
    rw [← List.mem_toFinset, ← h, Finset.mem_filter]
  · unfold IsGreedyOrder
    decide

/-- The partition of `{0, …, 12}`: five sibling sets, the isolated leaf `4` and the labelled
root `10` as singletons. With `13 - 5 + 1 = 9` it lies in `Λ_[9]`. -/
example : (siblingPartition 9 exampleForest).1 = 13 ∧
    (siblingPartition 9 exampleForest).2.parts =
      {{0, 9}, {2, 3, 5}, {4}, {6, 7}, {8, 12}, {1, 11}, {10}} := by
  refine ⟨?_, ?_⟩
  · rw [siblingPartition_fst exampleForest_isForest, labellingOrder_eq exampleForest_order]
    rfl
  · rw [siblingPartition_parts exampleForest_isForest, labellingOrder_eq exampleForest_order]
    decide

/-- Read back from the partition: from `9`, the greedy order of its blocks with at least two
elements attaches them in the order of the labelling above. -/
example : IsGreedyOrder 9 [{2, 3, 5}, {0, 9}, {6, 7}, {1, 11}, {8, 12}] := by
  unfold IsGreedyOrder
  decide

/-- The forest is not trivial, so the forest correspondence is its sibling-set partition. -/
example : forestPartition 9 exampleForest = siblingPartition 9 exampleForest :=
  forestPartition_of_nontrivial (by decide)

end CSLibExtTest.Bioinformatics.Phylogenetics.SiblingPartition
