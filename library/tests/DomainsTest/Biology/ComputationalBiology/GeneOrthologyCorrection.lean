/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.GeneOrthologyCorrection

/-!
# Tests for gene tree correction guided by orthology

The genes of a gene tree are leaves of it; in any rooted binary tree on `L ⊕ I`, every gene lies
in the clade of its own vertex; for any map, a speciation node is not a duplication node, and every
such tree satisfies the empty set of pairs.
-/

namespace DomainsTest.Biology.ComputationalBiology.GeneOrthologyCorrection

open Domains.Biology.ComputationalBiology.GeneOrthologyCorrection
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted (RootedBinTree)

variable {L I W : Type*} [Fintype L] [Fintype I] [Fintype W]

/-- Every gene `g` is a leaf of a gene tree. -/
example (T : RootedBinTree (L ⊕ I)) (hT : IsGeneTree T) (g : L) : T.IsLeaf (Sum.inl g) :=
  ((isGeneTree_iff T).1 hT _).2 ⟨g, rfl⟩

/-- In any rooted binary tree on `L ⊕ I`, every gene `g` lies in the clade of the vertex
`Sum.inl g`. -/
example (T : RootedBinTree (L ⊕ I)) (g : L) : g ∈ clade T (Sum.inl g) :=
  (mem_clade_iff T _ g).2
    (WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted.le_refl T _)

/-- For any map `M`, a speciation node is not a duplication node. -/
example {V : Type*} [Fintype V] (T : RootedBinTree V) (M : V → W) (u : V)
    (h : IsSpeciation T M u) : ¬ IsDuplication T M u := by
  rw [isDuplication_iff]
  rintro ⟨-, c, hc, he⟩
  exact ((isSpeciation_iff T M u).1 h).2 c hc he

/-- Every rooted binary tree on `L ⊕ I` satisfies the empty set of pairs, for any map `M`. -/
example (T : RootedBinTree (L ⊕ I)) (M : L ⊕ I → W) : SatisfiesOrthology T M ∅ :=
  (satisfiesOrthology_iff T M ∅).2 fun _ h => absurd h (Finset.notMem_empty _)

end DomainsTest.Biology.ComputationalBiology.GeneOrthologyCorrection
