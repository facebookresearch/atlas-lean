/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted

/-!
# Maximum character probability on unrooted phylogenetic trees

Any vertex can serve as the root, even a labelled leaf. The parameter box, character probability
and character length use only the underlying graph and labels, so rooting changes none of them.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

/-- An **unrooted phylogenetic tree** on the taxa `X`: a finite tree whose leaves (degree-one
vertices) are exactly the labelled vertices, distinct taxa getting distinct leaves, and whose
other vertices have degree at least three. -/
structure UnrootedPhyloTree (X : Type) : Type 1 where
  /-- The vertex type. -/
  V : Type
  /-- The vertex type is finite. -/
  [fintype : Fintype V]
  /-- The tree. -/
  G : SimpleGraph V
  /-- Adjacency is decidable (so that degrees are defined). -/
  [decRel : DecidableRel G.Adj]
  /-- `G` is a tree. -/
  isTree : G.IsTree
  /-- The leaf of each taxon. -/
  label : X → V
  /-- Distinct taxa have distinct leaves. -/
  label_injective : Function.Injective label
  /-- The leaves are exactly the labelled vertices. -/
  degree_eq_one_iff : ∀ v, G.degree v = 1 ↔ v ∈ Set.range label
  /-- Every unlabelled vertex has degree at least three. -/
  three_le_degree : ∀ v ∉ Set.range label, 3 ≤ G.degree v

attribute [instance] UnrootedPhyloTree.fintype UnrootedPhyloTree.decRel

variable {X S : Type} [Fintype S]

/-- **Single-character maximum, unrooted** (Tuffley and Steel 1997): for an `r`-state character
`χ` (`r ≥ 2`) on an unrooted phylogenetic tree `T`, the maximum of `P[χ | T, p]` over the
parameter box is `r ^ (-(l(χ, T) + 1))`.

Source: Tuffley and Steel (1997). -/
public theorem isGreatest_charProb_unrooted (hS : 2 ≤ Fintype.card S)
    (T : UnrootedPhyloTree X) (χ : X → S) :
    IsGreatest {P | ∃ p, InBox (S := S) T.G p ∧ P = charProb T.G T.label p χ}
      (((Fintype.card S : ℝ) ^ (charLength T.G T.label χ + 1))⁻¹) := by
  obtain ⟨v⟩ := T.isTree.connected.nonempty
  let R : RootedPhyloTree X := {
    V := T.V
    G := T.G
    isTree := T.isTree
    label := T.label
    root := v
    label_injective := T.label_injective
    degree_label := fun x => (T.degree_eq_one_iff _).mpr ⟨x, rfl⟩
    three_le_degree := fun w hw _ => T.three_le_degree w hw
    two_le_degree_root := fun hv => le_trans (by decide : 2 ≤ 3) (T.three_le_degree v hv) }
  exact isGreatest_charProb_rooted hS R χ

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
