/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.WeightedQuartetScores

/-!
# Tests for support- and length-weighted quartet scores

Tree paths are paths, anchor paths consist of branches, path lengths are nonnegative, the weights
vanish on taxa that are not leaves of the gene tree, a non-resolution carries weight $0$, and the
zero weight gives the quartet score $0$.
-/

open Domains.Biology.Phylogenetics.WeightedQuartetScores

variable {X : Type} (T : GeneTree X)

-- The tree path between two vertices is a path.
example {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (u v : V) : (treePath hG u v).IsPath :=
  (hG.existsUnique_path u v).choose_spec.1

-- The quartet indicator takes the values `0` and `1` only.
example (a b c d : X) : T.quartetIndicator a b c d = 0 ∨ T.quartetIndicator a b c d = 1 := by
  unfold GeneTree.quartetIndicator
  split_ifs <;> simp

-- The quartet indicator vanishes when a taxon is not a leaf of the gene tree.
example (a b c d : X) (ha : a ∉ T.taxa) : T.quartetIndicator a b c d = 0 := by
  unfold GeneTree.quartetIndicator
  split_ifs with h <;> first | exact absurd h.1 ha | rfl

-- When some vertex lies on the three paths among `a`, `b` and `c`, the anchor is such a vertex.
example (a b c : T.taxa)
    (h : ∃ m, m ∈ (treePath T.isTree (T.leaf a).1 (T.leaf b).1).support ∧
      m ∈ (treePath T.isTree (T.leaf b).1 (T.leaf c).1).support ∧
      m ∈ (treePath T.isTree (T.leaf a).1 (T.leaf c).1).support) :
    T.anchor a b c ∈ (treePath T.isTree (T.leaf a).1 (T.leaf b).1).support := by
  unfold GeneTree.anchor
  split_ifs
  exact h.choose_spec.1

-- The branches between the anchors are branches of the gene tree.
example (a b c d : T.taxa) (e : Sym2 T.V) (he : e ∈ T.anchorPath a b c d) : e ∈ T.G.edgeSet := by
  unfold GeneTree.anchorPath at he
  exact (treePath T.isTree _ _).edges_subset_edgeSet (List.mem_toFinset.mp he)

-- Path lengths are nonnegative.
example (a b : T.taxa) : 0 ≤ T.pathLength a b := by
  unfold GeneTree.pathLength
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact T.len_nonneg e ((treePath T.isTree _ _).edges_subset_edgeSet he)

-- The three weights vanish when a taxon is not a leaf of the gene tree.
example (a b c d : X) (ha : a ∉ T.taxa) :
    T.supportWeight a b c d = 0 ∧ T.lengthWeight a b c d = 0 ∧ T.hybridWeight a b c d = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold GeneTree.supportWeight
    split_ifs with h <;> first | exact absurd h.1 ha | rfl
  · unfold GeneTree.lengthWeight
    split_ifs with h <;> first | exact absurd h.1 ha | rfl
  · unfold GeneTree.hybridWeight
    split_ifs with h <;> first | exact absurd h.1 ha | rfl

-- A family of sets that is not a resolution into two pairs carries weight `0`.
example (w : X → X → X → X → ℝ) (Q : Finset X) : quartetWeight w Q ∅ = 0 := by
  classical
  unfold quartetWeight
  split_ifs with h
  · obtain ⟨x, -, -, hx⟩ := h
    have hne : (∅ : Finset (Finset X)).Nonempty := by
      rw [hx]
      exact Finset.insert_nonempty _ _
    exact absurd hne Finset.not_nonempty_empty
  · rfl

-- A weight that vanishes gives the quartet score `0`.
example [Fintype X] [DecidableEq X]
    (S : MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree X)
    (w : X → X → X → X → ℝ) (hw : w = fun _ _ _ _ => 0) :
    Cslib.Bioinformatics.Phylogenetics.Splits.quartetScore (quartetWeight w) S = 0 := by
  have h : quartetWeight w = fun _ _ => 0 := by
    funext Q ρ
    unfold quartetWeight
    split_ifs <;> simp [hw]
  simp [h, Cslib.Bioinformatics.Phylogenetics.Splits.quartetScore]

-- The unweighted weight is the quartet indicator, so the unweighted score of a species tree is
-- the sum over the gene trees of its quartet score for the indicators read on the resolutions.
example [Fintype X] [DecidableEq X] {k : ℕ}
    (S : MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree X)
    (𝒢 : Fin k → GeneTree X) :
    weightedQuartetScore S 𝒢 .unweighted =
      ∑ i, Cslib.Bioinformatics.Phylogenetics.Splits.quartetScore
        (quartetWeight (𝒢 i).quartetIndicator) S := rfl
