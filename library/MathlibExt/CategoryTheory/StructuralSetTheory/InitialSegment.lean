/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.StructuralSetTheory.InternalGraph

/-!
# Initial segments of internal graphs

An initial segment is a subobject closed under predecessors. Restriction uses the pullback of
the relation subobject, so it forms an internal graph on the subobject rather than a graph on
an externally selected subset of global elements. An initial segment of an extensional graph
is extensional.

## References

* [M. Shulman, *Comparing material and structural set theories*
  (§8, Definition 8.12 and Lemma 8.13)][shulman2018materialStructural]
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.StructuralSetTheory.InternalGraph

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasTerminal C] [HasBinaryProducts C]
  {G : InternalGraph C}

/-- An initial segment is a subobject closed under predecessors.

Source: [M. Shulman, *Comparing material and structural set theories*
(§8, Definition 8.12)][shulman2018materialStructural]. -/
def IsInitialSegment (G : InternalGraph C) (S : Subobject G.vertices) : Prop :=
  ∀ x y : ⊤_ C ⟶ G.vertices, G.Rel x y → S.Factors y → S.Factors x

variable [HasPullbacks C]

/-- The full internal subgraph on a subobject, with relation induced by pullback. -/
def restrict (G : InternalGraph C) (S : Subobject G.vertices) : InternalGraph C where
  vertices := S
  relation := (Subobject.pullback (prod.map S.arrow S.arrow)).obj G.relation

/-- The induced relation agrees with the ambient relation after the inclusion. -/
theorem restrict_rel_iff (S : Subobject G.vertices) (x y : ⊤_ C ⟶ (S : C)) :
    (G.restrict S).Rel x y ↔ G.Rel (x ≫ S.arrow) (y ≫ S.arrow) := by
  change ((Subobject.pullback (prod.map S.arrow S.arrow)).obj G.relation).Factors
    (prod.lift x y) ↔ _
  rw [pullback_factors_iff]
  simp [Rel]

/-- Any initial segment of an extensional internal graph is extensional with its induced relation.
In well-pointed categories this is the source's lemma; the statement in a general category
uses the global-element formulations of extensionality and initiality.

Source: [M. Shulman, *Comparing material and structural set theories*
(§8, Lemma 8.13)][shulman2018materialStructural]. -/
theorem IsExtensional.restrict (hext : G.IsExtensional) (S : Subobject G.vertices)
    (hS : G.IsInitialSegment S) : (G.restrict S).IsExtensional := by
  intro x y hxy
  have forward {x y : ⊤_ C ⟶ (S : C)}
      (hxy : ∀ z, (G.restrict S).Rel z x → (G.restrict S).Rel z y)
      {z : ⊤_ C ⟶ G.vertices} (hz : G.Rel z (x ≫ S.arrow)) :
      G.Rel z (y ≫ S.arrow) := by
    have hmem := hS z (x ≫ S.arrow) hz (Subobject.factors_comp_arrow x)
    let z' := S.factorThru z hmem
    have hz' : (G.restrict S).Rel z' x := by
      apply (restrict_rel_iff S z' x).mpr
      simpa [z'] using hz
    have := (restrict_rel_iff S z' y).mp (hxy z' hz')
    simpa [z'] using this
  apply (cancel_mono S.arrow).mp
  apply hext
  intro z
  exact ⟨forward (fun z => (hxy z).mp), forward (fun z => (hxy z).mpr)⟩

end CategoryTheory.StructuralSetTheory.InternalGraph
