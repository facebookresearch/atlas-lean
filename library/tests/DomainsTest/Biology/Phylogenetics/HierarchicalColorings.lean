/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.HierarchicalColorings
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for binary cotrees and hierarchical colorings

On the path `0 - 1 - 2`, whose middle vertex is joined to the two others:

* a binary cotree of the path, the join of `1` with the disjoint union of `0` and `2`, and the
  tree `node false (leaf 0) (node true (leaf 1) (leaf 2))`, which is not one;
* the preorder code of that cotree;
* the coloring `(1, 0, 1)`, which is hierarchical along the cotree and greedy, and the coloring
  `(1, 0, 2)`, which is not hierarchical along it;
* `{0, 2}` is a module of the path and `{0, 1}` is not.
-/

open SimpleGraph Domains.Biology.Phylogenetics.HierarchicalColorings BinaryCotree

namespace DomainsTest.Biology.Phylogenetics.HierarchicalColorings

/-- The path `0 - 1 - 2`: two distinct vertices are adjacent when one of them is `1`. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun x _ => x = 1

instance instDecidableRelPath3Adj : DecidableRel path3.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (x = 1 ∨ y = 1)))

/-- The join of `1` with the disjoint union of `0` and `2`. -/
def pathTree : BinaryCotree (Fin 3) := node true (leaf 1) (node false (leaf 0) (leaf 2))

lemma pathTree_isCotreeOf : pathTree.IsCotreeOf path3 := by
  refine ⟨?_, ?_⟩
  · ext v
    fin_cases v <;> simp [pathTree, leaves]
  · intro t l r h
    simp only [pathTree, nodes, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff,
      node.injEq, reduceCtorEq, or_false, false_or] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      refine ⟨?_, ?_⟩ <;>
      simp [leaves, path3]

-- The vertices `0` and `1` are adjacent, so they cannot be split by a disjoint union.
example : ¬ (node false (leaf 0) (node true (leaf 1) (leaf 2)) : BinaryCotree (Fin 3)).IsCotreeOf
    path3 := by
  rintro ⟨-, h⟩
  have := ((h false (leaf 0) (node true (leaf 1) (leaf 2)) (Set.mem_insert _ _)).2 0 rfl 1
    (Or.inl rfl)).1
  simp [path3] at this

-- The preorder code lists the root, the leaf `1`, the disjoint union, and the leaves `0` and `2`.
example : pathTree.code Fin.val = [(1, 1), (0, 1), (1, 0), (0, 0), (0, 2)] := rfl

/-- The coloring `(1, 0, 1)` of the path. -/
def pathColoring : path3.Coloring (Fin 2) :=
  Coloring.mk ![1, 0, 1] (by
    intro v w h
    revert h
    revert v w
    decide)

lemma pathColoring_apply (v : Fin 3) : pathColoring v = ![1, 0, 1] v := rfl

-- At the join the color sets `{0}` and `{1}` are disjoint; at the disjoint union both are `{1}`.
example : IsHierarchicalAlong pathColoring pathTree := by
  refine ⟨pathTree_isCotreeOf, fun l r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp [pathTree, nodes] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [leaves, pathColoring_apply]
  · simp [pathTree, nodes] at h
    obtain ⟨rfl, rfl⟩ := h
    left
    simp [leaves, pathColoring_apply]

-- Coloring the middle vertex first with color `0` and then the ends with color `1` is a greedy run.
example : IsGreedy pathColoring := by
  refine ⟨Fin.val, ![1, 0, 2], fun _ _ _ _ h => Fin.val_injective h, by decide, ?_⟩
  intro v c _ hlt
  fin_cases v <;> fin_cases c <;> first | exact absurd hlt (by decide) | decide

/-- The coloring `(1, 0, 2)` of the path. -/
def pathColoring' : path3.Coloring (Fin 3) :=
  Coloring.mk ![1, 0, 2] (by
    intro v w h
    revert h
    revert v w
    decide)

lemma pathColoring'_apply (v : Fin 3) : pathColoring' v = ![1, 0, 2] v := rfl

-- At the disjoint union of `0` and `2` the color sets `{1}` and `{2}` are not nested.
example : ¬ IsHierarchicalAlong pathColoring' pathTree := by
  rintro ⟨-, h⟩
  rcases (h (leaf 0) (leaf 2)).2 (Or.inr (Or.inr (Set.mem_insert _ _))) with h' | h' <;>
    simp [leaves, pathColoring'_apply] at h'

-- The middle vertex is adjacent to both ends, so `{0, 2}` is a module.
example : IsModuleIn path3 Set.univ {0, 2} := by
  refine ⟨⟨0, by simp⟩, Set.subset_univ _, fun y hy => ?_⟩
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
    at hy
  right
  fin_cases y <;> simp_all [path3]

-- The end `2` is adjacent to `1` but not to `0`, so `{0, 1}` is not a module.
example : ¬ IsModuleIn path3 Set.univ {0, 1} := by
  rintro ⟨-, -, h⟩
  rcases h 2 (by simp) with h' | h'
  · exact h' 1 (by simp) (by decide)
  · exact absurd (h' 0 (by simp)) (by decide)

end DomainsTest.Biology.Phylogenetics.HierarchicalColorings
