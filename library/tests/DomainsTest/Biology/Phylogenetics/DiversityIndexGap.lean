/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.DiversityIndexGap
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for phylogenetic diversity and summed diversity indices -/

namespace DomainsTest.Biology.Phylogenetics.DiversityIndexGap

open Domains.Biology.Phylogenetics.DiversityIndexGap
open WantedExt.Biology.PhylogeneticShapleyWanted

/-- The rooted binary tree with root `0`, children `1` and `2` of the root, and children `3` and
`4` of `1`. -/
private def threeLeafTree : Digraph (Fin 5) where
  Adj u v := (u, v) ∈ ({(0, 1), (0, 2), (1, 3), (1, 4)} : Finset (Fin 5 × Fin 5))

private instance instDecidableRelThreeLeafTreeAdj : DecidableRel threeLeafTree.Adj :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ _))

/-- The three taxa label the leaves `2`, `3` and `4`. -/
private def leafOf (x : Fin 3) : Fin 5 := ⟨x.val + 2, by omega⟩

/-- The parent of each vertex, with the root sent to itself. -/
private def up : Fin 5 → Fin 5 := ![0, 0, 0, 1, 1]

/-- The edges of the tree join each vertex other than the root to its parent `up`. -/
private theorem adj_iff {u v : Fin 5} : threeLeafTree.Adj u v ↔ v ≠ 0 ∧ up v = u := by
  revert u v
  decide

/-- Every vertex can be reached from its parent. -/
private theorem reach_up (v : Fin 5) : Relation.ReflTransGen threeLeafTree.Adj (up v) v := by
  by_cases hv : v = 0
  · subst hv
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (adj_iff.mpr ⟨hv, rfl⟩)

/-- The vertices from which `v` can be reached are `v`, its parent and its grandparent. -/
private theorem reach_iff {u v : Fin 5} :
    Relation.ReflTransGen threeLeafTree.Adj u v ↔ u = v ∨ u = up v ∨ u = up (up v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      obtain ⟨-, rfl⟩ := adj_iff.mp hbc
      have hup : ∀ w : Fin 5, up (up (up w)) = up (up w) := by decide
      rcases ih with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr (h.trans (hup c)))
  · rintro (rfl | rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · exact reach_up v
    · exact (reach_up (up v)).trans (reach_up v)

/-- The tree is a rooted binary tree with root `0`. -/
example : IsBinaryTree threeLeafTree 0 := by
  refine ⟨Digraph.isRootedTree_iff.mpr ⟨fun u h => ?_, fun v hv => ?_, fun v => ?_⟩, by decide⟩
  · exact (adj_iff.mp h).1 rfl
  · exact ⟨up v, adj_iff.mpr ⟨hv, rfl⟩, fun u hu => (adj_iff.mp hu).2.symm⟩
  · refine reach_iff.mpr ?_
    revert v
    decide

/-- One edge `0 → 1`. -/
private def stick : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

private instance instDecidableRelStickAdj : DecidableRel stick.Adj :=
  fun u v => inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- A root with a single child is not a rooted binary tree. -/
example : ¬ IsBinaryTree stick 0 := fun h => absurd (h.2 0 (by decide)) (by decide)

/-- The taxa at the leaves `2` and `3` form a chain whose first parent is the root: the parent `1`
of the leaf `3` is a child of the root, the parent of the leaf `2`. -/
example : IsTaxonChain threeLeafTree leafOf {0, 1} 0 := by
  unfold IsTaxonChain
  decide

/-- A single taxon is a chain whose first parent is its parent. -/
example : IsTaxonChain threeLeafTree leafOf {2} 1 := by
  unfold IsTaxonChain
  decide

/-- The taxa at the leaves `2` and `3` do not form a chain whose first parent is `1`: the parent of
the leaf `2` is the root, which is not below `1`. -/
example : ¬ IsTaxonChain threeLeafTree leafOf {0, 1} 1 := by
  unfold IsTaxonChain
  decide

/-- The total length of the tree is the sum of its four edge lengths. -/
example : totalLength threeLeafTree (fun u v => (u.val + v.val : ℝ)) = 12 := by
  classical
  simp only [totalLength, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_five]
  simp [threeLeafTree]
  norm_num

/-- With unit lengths, the taxon at the leaf `3` gets the whole length of its own edge and half
the length of the edge `0 → 1` into its parent, which has two children: $1 + 1/2 = 3/2$. -/
example : equalSplits threeLeafTree leafOf (fun _ _ => 1) 1 = 3 / 2 := by
  have hpath : ∀ e : Fin 5 × Fin 5, threeLeafTree.Adj e.1 e.2 ∧
      (1 : Fin 3) ∈ descendantTaxa threeLeafTree leafOf e.2 ↔ e = (0, 1) ∨ e = (1, 3) := by
    rintro ⟨u, v⟩
    simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and, reach_iff, adj_iff,
      leafOf, Prod.mk.injEq]
    revert u v
    decide
  have hbelow : ∀ v w : Fin 5, Relation.ReflTransGen threeLeafTree.Adj v w ∧
      Relation.TransGen threeLeafTree.Adj w (leafOf 1) ↔
        (v = 0 ∨ v = 1) ∧ w = 1 ∨ v = 0 ∧ w = 0 := by
    intro v w
    simp only [Relation.TransGen.head'_iff, reach_iff, adj_iff, leafOf]
    revert v w
    decide
  have hE : (Finset.univ.filter fun e : Fin 5 × Fin 5 => e = (0, 1) ∨ e = (1, 3)) =
      {(0, 1), (1, 3)} := by
    decide
  have h1 : (Finset.univ.filter fun w : Fin 5 => ((1 : Fin 5) = 0 ∨ (1 : Fin 5) = 1) ∧ w = 1 ∨
      (1 : Fin 5) = 0 ∧ w = 0) = {1} := by
    decide
  have h3 : (Finset.univ.filter fun w : Fin 5 => ((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) ∧ w = 1 ∨
      (3 : Fin 5) = 0 ∧ w = 0) = ∅ := by
    decide
  have hc : (Finset.univ.filter (threeLeafTree.Adj 1)).card = 2 := by
    decide
  unfold equalSplits
  rw [Finset.filter_congr_decidable, Finset.filter_congr fun e _ => hpath e, hE,
    Finset.sum_pair (by decide)]
  dsimp only
  classical
  rw [Finset.filter_congr fun w _ => hbelow _ w, h1, Finset.prod_singleton,
    Finset.filter_congr_decidable, hc, Finset.filter_congr fun w _ => hbelow _ w, h3,
    Finset.prod_empty]
  norm_num

/-- With all edge lengths `0`, the Equal Splits index of every taxon is `0`. -/
example (a : Fin 3) : equalSplits threeLeafTree leafOf (fun _ _ => 0) a = 0 := by
  simp [equalSplits]

/-- The diversity difference of the empty set is `0`, whatever the index. -/
example (length : Fin 5 → Fin 5 → ℝ) (φ : Fin 3 → ℝ) :
    diversityDifference threeLeafTree leafOf length φ ∅ = 0 := by
  simp [diversityDifference, rootedPD]

end DomainsTest.Biology.Phylogenetics.DiversityIndexGap
