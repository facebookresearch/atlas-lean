/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveEquivalence

/-!
# Tests for equivalences in a simplicial nerve

Isomorphisms of a simplicial category satisfy the hypotheses of
`CategoryTheory.SimplicialNerve.isEquivalenceEdge_morEdge`.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.SimplicialNerve
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open scoped Simplicial

universe v u

namespace MathlibExtTest.AlgebraicTopology.CategoricalSource.NerveEquivalenceTest

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {a b : C}

/- Every morphism of a simplicial category is homotopic to itself. -/
lemma homHomotopic_refl (f : a ⟶ b) : HomHomotopic f f :=
  ⟨SSet.Edge.id _⟩

/- An isomorphism gives an equivalence in the simplicial nerve. -/
example (e : a ≅ b) : IsEquivalenceEdge (SimplicialNerve C) (morEdge e.hom) := by
  refine isEquivalenceEdge_morEdge e.hom e.inv ?_ ?_
  · rw [e.hom_inv_id]
    exact homHomotopic_refl _
  · rw [e.inv_hom_id]
    exact homHomotopic_refl _

end MathlibExtTest.AlgebraicTopology.CategoricalSource.NerveEquivalenceTest
