/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.UnrootedShapleyTransformation

/-! # Tests for the Shapley transformation of an unrooted phylogenetic tree

* In every tree, a coalition with one taxon has worth `0` in the phylogenetic tree game.
* On the quartet tree with the cherries `{0, 1}` and `{2, 3}`, built from its clusters seen from
  the leaf of `3`, there is one internal edge and the null space of the Shapley transformation
  matrix has dimension one (`ker_shapleyMatrix`).
* The identity isomorphism gives permutation-equivalent matrices (`shapleyMatrix_iso`).
* For the two trees of `exists_not_iso_shapleyMatrix`, the Shapley values agree when every edge
  has length one, although the trees are not isomorphic.
-/

namespace DomainsTest.Biology.Phylogenetics.UnrootedShapleyTransformation

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.GameTheory.ShapleyValue
open Domains.Biology.Phylogenetics.UnrootedShapleyTransformation

-- A coalition with one taxon has worth zero: every edge has the taxon on one of its sides.
example {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)
    (α : T.G.edgeSet → ℝ) (i : X) : (pdGame T α).charFun {i} = 0 := by
  classical
  simp only [pdGame]
  refine Finset.sum_eq_zero fun e _ => ite_eq_right ?_
  rintro ⟨j, hj, k, hk, hjk⟩
  rw [Set.mem_singleton_iff] at hj hk
  rw [hj, hk] at hjk
  apply hjk
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk p v =>
    change (i ∈ edgeSide T p v ∧ i ∈ edgeSide T p v) ∨ (i ∈ edgeSide T v p ∧ i ∈ edgeSide T v p)
    by_cases hi : i ∈ edgeSide T p v
    · exact Or.inl ⟨hi, hi⟩
    · have : i ∈ edgeSide T v p := by
        rw [← compl_edgeSide T he]
        exact Finset.mem_compl.mpr hi
      exact Or.inr ⟨this, this⟩

-- The quartet tree with the cherries `{0, 1}` and `{2, 3}`, seen from the leaf of `3`.
private def quartetClusters : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {0, 1}, {0, 1, 2}}

attribute [local instance high] Finset.decidableDforallFinset in
private theorem isBinaryHierarchy_quartetClusters :
    IsBinaryHierarchy (Finset.univ.erase (3 : Fin 4)) quartetClusters := by
  unfold IsBinaryHierarchy quartetClusters
  decide

-- On a tree with four taxa there is one internal edge, and the null space has dimension one.
example : ∃ T : UnrootedBinaryTree (Fin 4), (internalEdges T).card = 1 ∧
    Module.finrank ℝ (LinearMap.ker (shapleyMatrix T).mulVecLin) = 1 := by
  obtain ⟨T, -⟩ := exists_clusterSet_eq 3 quartetClusters isBinaryHierarchy_quartetClusters
  obtain ⟨-, h1, h2, -, -⟩ := ker_shapleyMatrix T (by decide)
  exact ⟨T, h1, h2⟩

-- The identity isomorphism of a tree.
example {X : Type} [Fintype X] (T : UnrootedBinaryTree X) :
    ∃ σ : X ≃ X, ∃ τ : T.G.edgeSet ≃ T.G.edgeSet,
      ∀ i k, shapleyMatrix T (σ i) (τ k) = shapleyMatrix T i k :=
  let ⟨σ, τ, h, _⟩ := shapleyMatrix_iso T T (SimpleGraph.Iso.refl)
  ⟨σ, τ, h⟩

-- Two non-isomorphic trees whose Shapley values agree when every edge has length one.
example : ∃ T₁ T₂ : UnrootedBinaryTree (Fin 16), IsEmpty (T₁.G ≃g T₂.G) ∧
    shapleyFormula (pdGame T₂ fun _ => 1) = shapleyFormula (pdGame T₁ fun _ => 1) := by
  obtain ⟨T₁, T₂, hiso, τ, -, -, -, hSV⟩ := exists_not_iso_shapleyMatrix
  exact ⟨T₁, T₂, hiso, hSV fun _ => 1⟩

end DomainsTest.Biology.Phylogenetics.UnrootedShapleyTransformation
