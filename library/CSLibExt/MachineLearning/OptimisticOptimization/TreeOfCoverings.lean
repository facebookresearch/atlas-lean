/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import CSLibExt.MachineLearning.OptimisticOptimization.HierarchicalPartition

/-!
# Trees of coverings

A tree of coverings of a measurable space `X` gives, for every depth `h` and every index
`i : Fin (2 ^ h)`, a measurable set `region h i ⊆ X`, the region of the node `(h, i)`, such that
the region of the root `(0, 0)` is `X` and the region of each node `(h, i)` is the union of the
regions of its two children `(h + 1, 2 * i)` and `(h + 1, 2 * i + 1)`. The regions need not be
disjoint, and they may be empty.

## Main definitions

* `TreeOfCoverings X`: a tree of coverings of the measurable space `X`.
* `TreeOfCoverings.IsDescendant`: the descendants of a node form the smallest set of nodes that
  contains the node and, with each of its nodes, the two children of that node.
* `HierarchicalPartition.toTreeOfCoverings`: the tree of coverings whose regions are the cells of a
  hierarchical partition with branching factor `2` whose cells are measurable.

## Main statements

* `TreeOfCoverings.isDescendant_iff`: the descendants of a node are the node itself and the
  descendants of its two children.
* `TreeOfCoverings.region_subset_of_isDescendant`: the region of a descendant of a node lies in the
  region of the node, by induction on the descendant relation.
* `TreeOfCoverings.iUnion_region`: the `2 ^ h` regions of depth `h` cover `X`, by induction on `h`.
* `HierarchicalPartition.exists_treeOfCoverings`: the cells of a hierarchical partition with
  branching factor `2` whose cells are measurable are the regions of a tree of coverings.

## Conventions

Indices are counted from `0`: the regions of depth `h` are indexed by `Fin (2 ^ h)`, that is by
`0 ≤ i ≤ 2 ^ h - 1`, the root is the node `(0, 0)`, and the children of the node `(h, i)` are the
nodes `(h + 1, 2 * i)` and `(h + 1, 2 * i + 1)`. The source counts indices from `1`: its node
`(h, i)`, `1 ≤ i ≤ 2 ^ h`, with region `P_{h,i}`, is the node `(h, i - 1)` here, its root `(0, 1)`
is the node `(0, 0)`, and its children `(h + 1, 2 i - 1)` and `(h + 1, 2 i)` of `(h, i)` are the
nodes `(h + 1, 2 (i - 1))` and `(h + 1, 2 (i - 1) + 1)` here. The source writes its condition (2)
as `P_{h,i} = P_{h+1,2i-1} ∪ P_{h,2i}`, a misprint for the second child `P_{h+1,2i}`, which is the
relation stated here and the one its analysis uses.

The children `(h + 1, 2 * i + k)`, `k : Fin 2`, of the node `(h, i)` of a hierarchical partition
with branching factor `2` are the children `(h + 1, 2 * i)` and `(h + 1, 2 * i + 1)` of the node
`(h, i)` here, so that the cells of such a partition are the regions of a tree of coverings, with
the same indices, when they are measurable.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 3, conditions (1) and (2).
-/

@[expose] public section

open Set

namespace Cslib.MachineLearning.OptimisticOptimization

/- The index `2 * i` of the first child of the node `(h, i)` is a valid index of depth `h + 1`:
the bound `HierarchicalPartition.child_lt` with `K = 2` and `k = 0`. -/
theorem TreeOfCoverings.two_mul_lt {h : ℕ} (i : Fin (2 ^ h)) : 2 * (i : ℕ) < 2 ^ (h + 1) :=
  HierarchicalPartition.child_lt i 0

/- The index `2 * i + 1` of the second child of the node `(h, i)` is a valid index of depth
`h + 1`: the bound `HierarchicalPartition.child_lt` with `K = 2` and `k = 1`. -/
theorem TreeOfCoverings.two_mul_add_one_lt {h : ℕ} (i : Fin (2 ^ h)) :
    2 * (i : ℕ) + 1 < 2 ^ (h + 1) :=
  HierarchicalPartition.child_lt i 1

/-- **Tree of coverings.** A tree of coverings of a measurable space `X`: for every depth `h : ℕ`
and every index `i : Fin (2 ^ h)`, that is `0 ≤ i ≤ 2 ^ h - 1`, a measurable set
`region h i ⊆ X`, the region of the node `(h, i)`, such that the region of the root `(0, 0)`, the
only node of depth `0`, is the whole of `X`, and, for every node `(h, i)`, the region of `(h, i)` is
the union of the regions of the nodes `(h + 1, 2 * i)` and `(h + 1, 2 * i + 1)`. These two nodes
are the children of `(h, i)`, which is their parent. The regions need not be disjoint, and they
may be empty: the structure asks for neither.

Indices are counted from `0`, while the source counts them from `1`: the source's node `(h, i)`,
`1 ≤ i ≤ 2 ^ h`, with region `P_{h,i}`, is the node `(h, i - 1)` here, so that
`P_{h,i} = region h (i - 1)`; its root `(0, 1)` is the node `(0, 0)`, and its children
`(h + 1, 2 i - 1)` and `(h + 1, 2 i)` of `(h, i)` are the nodes `(h + 1, 2 (i - 1))` and
`(h + 1, 2 (i - 1) + 1)` here. The source writes its condition (2) as
`P_{h,i} = P_{h+1,2i-1} ∪ P_{h,2i}`, a misprint for the second child `P_{h+1,2i}`, which is the
relation stated here and the one its analysis uses. -/
@[ext]
structure TreeOfCoverings (X : Type*) [MeasurableSpace X] where
  /-- The region of the node `(h, i)`. -/
  region (h : ℕ) : Fin (2 ^ h) → Set X
  /-- Each region is measurable. -/
  measurableSet_region (h : ℕ) (i : Fin (2 ^ h)) : MeasurableSet (region h i)
  /-- The region of the root, the only node of depth `0`, is the whole of `X`. -/
  region_zero (i : Fin (2 ^ 0)) : region 0 i = univ
  /-- The regions of the two children of a node have the region of the node as their union. -/
  union_children (h : ℕ) (i : Fin (2 ^ h)) :
    region (h + 1) ⟨2 * i, TreeOfCoverings.two_mul_lt i⟩ ∪
      region (h + 1) ⟨2 * i + 1, TreeOfCoverings.two_mul_add_one_lt i⟩ = region h i

namespace TreeOfCoverings

/-- **Descendants of a node in a tree of coverings.** Consider the infinite binary tree whose nodes
are the pairs `(h, i)` with `h : ℕ` and `i : Fin (2 ^ h)`, with root `(0, 0)`, the children of
`(h, i)` being `(h + 1, 2 * i)` and `(h + 1, 2 * i + 1)`, as in a tree of coverings
(`TreeOfCoverings`). The descendants of a node `(h, i)` form the smallest set of nodes that
contains `(h, i)` and, with each of its nodes `(g, j)`, the two children `(g + 1, 2 * j)` and
`(g + 1, 2 * j + 1)` of that node: `IsDescendant h i g j` says that the node `(g, j)`, of depth `g`
and index `j : Fin (2 ^ g)`, is a descendant of the node `(h, i)`. See `isDescendant_iff` for the
descendants of a node through its children.

Indices are counted from `0`, as in `TreeOfCoverings`: the source's node `(h, i)`,
`1 ≤ i ≤ 2 ^ h`, is the node `(h, i - 1)` here, its root `(0, 1)` is `(0, 0)`, and its children
`(h + 1, 2 i - 1)` and `(h + 1, 2 i)` are `(h + 1, 2 (i - 1))` and `(h + 1, 2 (i - 1) + 1)`. The
relation depends on the indices only, not on the regions of a tree. -/
inductive IsDescendant (h : ℕ) (i : Fin (2 ^ h)) : (g : ℕ) → Fin (2 ^ g) → Prop
  /- The node `(h, i)` is a descendant of itself. -/
  | refl : IsDescendant h i h i
  /- The first child of a descendant is a descendant. -/
  | left {g : ℕ} {j : Fin (2 ^ g)} :
      IsDescendant h i g j → IsDescendant h i (g + 1) ⟨2 * j, two_mul_lt j⟩
  /- The second child of a descendant is a descendant. -/
  | right {g : ℕ} {j : Fin (2 ^ g)} :
      IsDescendant h i g j → IsDescendant h i (g + 1) ⟨2 * j + 1, two_mul_add_one_lt j⟩

/- A descendant of the first child of a node is a descendant of the node. -/
theorem IsDescendant.of_two_mul {h g : ℕ} {i : Fin (2 ^ h)} {j : Fin (2 ^ g)}
    (hd : IsDescendant (h + 1) ⟨2 * i, two_mul_lt i⟩ g j) : IsDescendant h i g j := by
  induction hd with
  | refl => exact .left .refl
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/- A descendant of the second child of a node is a descendant of the node. -/
theorem IsDescendant.of_two_mul_add_one {h g : ℕ} {i : Fin (2 ^ h)} {j : Fin (2 ^ g)}
    (hd : IsDescendant (h + 1) ⟨2 * i + 1, two_mul_add_one_lt i⟩ g j) : IsDescendant h i g j := by
  induction hd with
  | refl => exact .right .refl
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- **Descendants of a node through its children.** For nodes of the infinite binary tree of
`IsDescendant`, with indices counted from `0` (a node `(h, i)` has a depth `h : ℕ` and an index
`i : Fin (2 ^ h)`, and its children are `(h + 1, 2 * i)` and `(h + 1, 2 * i + 1)`), a node `(g, j)`
is a descendant of `(h, i)` if and only if `(g, j) = (h, i)`, or `(g, j)` is a descendant of
`(h + 1, 2 * i)`, or `(g, j)` is a descendant of `(h + 1, 2 * i + 1)`. The equality of the nodes is
that of the pairs `⟨g, j⟩ = ⟨h, i⟩` in `Σ g, Fin (2 ^ g)`, as the type of an index depends on its
depth.

With the source's indices from `1`, its node `(h, i)`, `1 ≤ i ≤ 2 ^ h`, is the node `(h, i - 1)`
here, and its children `(h + 1, 2 i - 1)` and `(h + 1, 2 i)` are the nodes `(h + 1, 2 (i - 1))` and
`(h + 1, 2 (i - 1) + 1)` here. -/
theorem isDescendant_iff {h g : ℕ} {i : Fin (2 ^ h)} {j : Fin (2 ^ g)} :
    IsDescendant h i g j ↔ (⟨g, j⟩ : Σ g, Fin (2 ^ g)) = ⟨h, i⟩ ∨
      IsDescendant (h + 1) ⟨2 * i, two_mul_lt i⟩ g j ∨
      IsDescendant (h + 1) ⟨2 * i + 1, two_mul_add_one_lt i⟩ g j := by
  constructor
  · intro hd
    induction hd with
    | refl => exact Or.inl rfl
    | left _ ih =>
      rcases ih with e | e | e
      · cases e
        exact Or.inr (Or.inl .refl)
      · exact Or.inr (Or.inl e.left)
      · exact Or.inr (Or.inr e.left)
    | right _ ih =>
      rcases ih with e | e | e
      · cases e
        exact Or.inr (Or.inr .refl)
      · exact Or.inr (Or.inl e.right)
      · exact Or.inr (Or.inr e.right)
  · rintro (e | e | e)
    · cases e
      exact .refl
    · exact e.of_two_mul
    · exact e.of_two_mul_add_one

variable {X : Type*} [MeasurableSpace X] (T : TreeOfCoverings X)

theorem region_two_mul_subset (h : ℕ) (i : Fin (2 ^ h)) :
    T.region (h + 1) ⟨2 * i, two_mul_lt i⟩ ⊆ T.region h i :=
  T.union_children h i ▸ subset_union_left

theorem region_two_mul_add_one_subset (h : ℕ) (i : Fin (2 ^ h)) :
    T.region (h + 1) ⟨2 * i + 1, two_mul_add_one_lt i⟩ ⊆ T.region h i :=
  T.union_children h i ▸ subset_union_right

/-- **The region of a descendant lies in the region of the node.** Let `T` be a tree of coverings
of a measurable space `X`, with nodes `(h, i)`, `h : ℕ` and `i : Fin (2 ^ h)`. If the node `(g, j)`
is a descendant of the node `(h, i)` (`IsDescendant h i g j`), then the region of `(g, j)` is
contained in the region of `(h, i)`: `T.region g j ⊆ T.region h i`. Indices are counted from `0`,
as in `TreeOfCoverings`: the source's node `(h, i)`, `1 ≤ i ≤ 2 ^ h`, is the node `(h, i - 1)`
here. -/
theorem region_subset_of_isDescendant {h g : ℕ} {i : Fin (2 ^ h)} {j : Fin (2 ^ g)}
    (hij : IsDescendant h i g j) : T.region g j ⊆ T.region h i := by
  induction hij with
  | refl => exact subset_rfl
  | left _ ih => exact (T.region_two_mul_subset _ _).trans ih
  | right _ ih => exact (T.region_two_mul_add_one_subset _ _).trans ih

/-- **The regions of each depth cover the space.** Let `T` be a tree of coverings of a measurable
space `X`. For every depth `h`, the union of the `2 ^ h` regions `T.region h i`,
`i : Fin (2 ^ h)`, is the whole of `X`. Indices are counted from `0`, as in `TreeOfCoverings`:
these are the source's regions `P_{h,1}, …, P_{h,2^h}`, with `P_{h,i} = T.region h (i - 1)`. -/
theorem iUnion_region (h : ℕ) : ⋃ i, T.region h i = univ := by
  induction h with
  | zero =>
    exact eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨⟨0, by simp⟩, T.region_zero _ ▸ mem_univ x⟩
  | succ h ih =>
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (ih ▸ mem_univ x)
    rw [← T.union_children h i] at hi
    exact hi.elim (fun hx ↦ mem_iUnion.2 ⟨_, hx⟩) fun hx ↦ mem_iUnion.2 ⟨_, hx⟩

end TreeOfCoverings

namespace HierarchicalPartition

variable {X : Type*} [MeasurableSpace X]

/- The tree of coverings whose regions are the cells of a hierarchical partition `P` with
branching factor `2` whose cells are measurable: the children `(h + 1, 2 * i + k)`, `k : Fin 2`,
of the node `(h, i)` in `P` are the children `(h + 1, 2 * i)` and `(h + 1, 2 * i + 1)` in the
tree. -/
def toTreeOfCoverings (P : HierarchicalPartition X 2)
    (hP : ∀ h i, MeasurableSet (P.cell h i)) : TreeOfCoverings X where
  region := P.cell
  measurableSet_region := hP
  region_zero := P.cell_zero
  union_children h i := by
    rw [← P.iUnion_children h i]
    ext x
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, Fin.val_zero, Fin.val_one, Nat.add_zero]

theorem toTreeOfCoverings_region (P : HierarchicalPartition X 2)
    (hP : ∀ h i, MeasurableSet (P.cell h i)) : (P.toTreeOfCoverings hP).region = P.cell :=
  rfl

/-- **A binary hierarchical partition with measurable cells is a tree of coverings.** Let `P` be a
hierarchical partition of a measurable space `X` with branching factor `2` whose cells are
measurable. Then there is a tree of coverings `T` of `X` whose regions are the cells of `P`:
`T.region h i = P.cell h i` for every depth `h` and every index `i : Fin (2 ^ h)`, both counted
from `0`. With the source's indices from `1` for the tree, its region `P_{h,i}` is the cell
`X_{h,i-1}`, for `1 ≤ i ≤ 2 ^ h`. -/
theorem exists_treeOfCoverings (P : HierarchicalPartition X 2)
    (hP : ∀ h i, MeasurableSet (P.cell h i)) : ∃ T : TreeOfCoverings X, T.region = P.cell :=
  ⟨P.toTreeOfCoverings hP, rfl⟩

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
