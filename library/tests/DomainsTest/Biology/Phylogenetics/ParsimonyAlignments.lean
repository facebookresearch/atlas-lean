/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ParsimonyAlignments

/-!
# Tests for parsimony $A_k$-alignments

The tree with two taxa is a single edge between their leaves. On it:

* the constant character with value $\mathrm{true}$ has parsimony score $0$, and the character
  that is $\mathrm{true}$ exactly at taxon $1$ has score exactly $1$, and its set of taxa in state
  $\mathrm{true}$ is a split of the tree;
* the $A_2$-alignment is empty;
* the pending-subtree score of the edge is $0$;
* labelling the two leaves the other way round gives an isomorphic tree with the same alignments.
-/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Domains.Biology.Phylogenetics.ParsimonyAlignments

namespace DomainsTest.Biology.Phylogenetics.ParsimonyAlignments

/-- Both vertices of the edge have degree one. -/
theorem degree_top_two (v : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
  rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]

/-- The edge between two vertices is a tree. -/
theorem isTree_top_two : (⊤ : SimpleGraph (Fin 2)).IsTree :=
  SimpleGraph.pathGraph_two_eq_top ▸ SimpleGraph.isTree_pathGraph_add_one 1

/-- The tree with two taxa, whose leaves are labelled by the identity, and the same tree with its
two leaves labelled the other way round. -/
noncomputable def edgeTree (e : Fin 2 ≃ Fin 2) : UnrootedBinaryTree (Fin 2) where
  V := Fin 2
  G := ⊤
  isTree := isTree_top_two
  label := e.trans (Equiv.subtypeUnivEquiv degree_top_two).symm
  degree_eq_three v h := absurd (degree_top_two v) h

/-- On the two-taxon tree, the constant character with value true has parsimony score zero. -/
theorem parsimonyScore_const : parsimonyScore (edgeTree (Equiv.refl _)) (fun _ ↦ true) = 0 := by
  have h := parsimonyScore_le_card (edgeTree (Equiv.refl _)) (fun _ ↦ true) false
  simpa using h

/-- On the two-taxon tree, the character that is true exactly at taxon $1$ has parsimony score
exactly one. -/
theorem parsimonyScore_split :
    parsimonyScore (edgeTree (Equiv.refl _)) (fun x ↦ decide (x = 1)) = 1 :=
  le_antisymm ((parsimonyScore_le_card _ _ true).trans (by decide))
    (one_le_parsimonyScore _ (x := 0) (y := 1) (by decide))

/-- The taxa in state `true` of that character form a split of the tree. -/
theorem charSplit_split_mem_edgeSplits :
    Cslib.Bioinformatics.Phylogenetics.Splits.charSplit (fun x : Fin 2 ↦ decide (x = 1)) ∈
      Cslib.Bioinformatics.Phylogenetics.Splits.edgeSplits (edgeTree (Equiv.refl _)) :=
  charSplit_mem_edgeSplits_of_mem_alignment_one (by simp [alignment, parsimonyScore_split])

/-- The pending-subtree score of the only edge, between the leaves of the two taxa, is zero. -/
theorem nniPendingScore_edgeTree :
    nniPendingScore (edgeTree (Equiv.refl _)) ((edgeTree (Equiv.refl _)).label 0)
      ((edgeTree (Equiv.refl _)).label 1) = 0 := by
  classical
  have key : ∀ u v w : Fin 2, u ≠ v → u ≠ w → w ≠ v → False := by decide
  have hz (u v w : (edgeTree (Equiv.refl _)).V) (huv : u ≠ v)
      (hw : w ∈ ((edgeTree (Equiv.refl _)).G.neighborFinset u).erase v) : False := by
    obtain ⟨hwv, hw⟩ := Finset.mem_erase.mp hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact key u v w huv hw hwv
  have h01 : ((edgeTree (Equiv.refl _)).label 0 : (edgeTree (Equiv.refl _)).V) ≠
      (edgeTree (Equiv.refl _)).label 1 := fun h ↦
    absurd ((edgeTree (Equiv.refl _)).label.injective (Subtype.ext h)) (by decide)
  unfold nniPendingScore
  exact Nat.add_eq_zero_iff.mpr ⟨Finset.sum_eq_zero fun w hw ↦ (hz _ _ w h01 hw).elim,
    Finset.sum_eq_zero fun w hw ↦ (hz _ _ w h01.symm hw).elim⟩

/-- The $A_2$-alignment of the two-taxon tree is empty. -/
theorem alignment_two_eq_empty : alignment (edgeTree (Equiv.refl _)) 2 = ∅ :=
  alignment_eq_empty_of_lt _ (by simp)

/-- Exchanging the two vertices is an isomorphism between the two labellings that fixes every
label. -/
theorem edgeTree_iso : (edgeTree (Equiv.refl _)).Iso (edgeTree (Equiv.swap 0 1)) := by
  let s : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  refine ⟨⟨s, fun {a b} ↦ ?_⟩, fun x ↦ ?_⟩
  · change s a ≠ s b ↔ a ≠ b
    exact s.injective.ne_iff
  · rfl

/-- The two labellings have the same $A_k$-alignments for every $k$. -/
theorem alignment_edgeTree_swap (k : ℕ) :
    alignment (edgeTree (Equiv.refl _)) k = alignment (edgeTree (Equiv.swap 0 1)) k :=
  alignment_eq_of_iso edgeTree_iso k

end DomainsTest.Biology.Phylogenetics.ParsimonyAlignments
