/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Internal well-founded extensional graphs

A graph is an object with a binary relation subobject. Its well-foundedness quantifies over
inductive subobjects, rather than arbitrary predicates on the external type of global elements.
The global-element formulations of inductiveness and extensionality are intended for
well-pointed categories, as in structural set theory.

An automorphism of a well-founded extensional graph is the identity. The proof applies internal
well-foundedness to the equalizer of the automorphism and the identity. Consequently, two
relation-preserving isomorphisms out of such a graph are equal.

## References

* [M. Shulman, *Comparing material and structural set theories*
  (§8, Definitions 8.1(i)–(ii), 8.3, 8.10 and Lemma 8.15)][shulman2018materialStructural]
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.StructuralSetTheory

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasTerminal C] [HasBinaryProducts C]

/-- A graph internal to a category: a vertex object and a binary relation subobject.
The first coordinate is a predecessor of the second coordinate.

Source: [M. Shulman, *Comparing material and structural set theories*
(§8, Definitions 8.1(i)–(ii))][shulman2018materialStructural]. -/
structure InternalGraph (C : Type u) [Category.{v} C] [HasBinaryProducts C] where
  /-- The object of vertices. -/
  vertices : C
  /-- The predecessor relation. -/
  relation : Subobject (vertices ⨯ vertices)

namespace InternalGraph

variable (G : InternalGraph C)

/-- The predecessor relation on global elements of an internal graph. -/
def Rel (x y : ⊤_ C ⟶ G.vertices) : Prop :=
  G.relation.Factors (prod.lift x y)

/-- A subobject is inductive if it contains every vertex all of whose predecessors it contains.

Source: [M. Shulman, *Comparing material and structural set theories*
(§8, Definition 8.3)][shulman2018materialStructural]. -/
def IsInductive (S : Subobject G.vertices) : Prop :=
  ∀ x : ⊤_ C ⟶ G.vertices, (∀ y, G.Rel y x → S.Factors y) → S.Factors x

/-- Every inductive subobject is the whole vertex object. In a well-pointed category this is
internal well-foundedness as in the source; in a general category inductiveness here is tested
only on global elements.
This does not assume external `WellFounded` on the type of global elements.

Source: [M. Shulman, *Comparing material and structural set theories*
(§8, Definition 8.3)][shulman2018materialStructural]. -/
def IsWellFounded : Prop :=
  ∀ S : Subobject G.vertices, G.IsInductive S → S = ⊤

/-- Extensionality: global elements with the same predecessors are equal.

Source: [M. Shulman, *Comparing material and structural set theories*
(§8, Definition 8.10)][shulman2018materialStructural]. -/
def IsExtensional : Prop :=
  ∀ x y : ⊤_ C ⟶ G.vertices, (∀ z, G.Rel z x ↔ G.Rel z y) → x = y

variable {G} {H : InternalGraph C}

/-- An isomorphism of vertex objects preserves and reflects the graph relation. -/
def PreservesRelation (e : G.vertices ≅ H.vertices) : Prop :=
  ∀ x y : ⊤_ C ⟶ G.vertices,
    H.Rel (x ≫ e.hom) (y ≫ e.hom) ↔ G.Rel x y

/-- The inverse of a relation-preserving isomorphism preserves the relation. -/
theorem PreservesRelation.symm {e : G.vertices ≅ H.vertices}
    (he : PreservesRelation e) : PreservesRelation e.symm := by
  intro x y
  simpa using (he (x ≫ e.inv) (y ≫ e.inv)).symm

/-- A composite of relation-preserving isomorphisms preserves the relation. -/
theorem PreservesRelation.trans {K : InternalGraph C}
    {e : G.vertices ≅ H.vertices} {f : H.vertices ≅ K.vertices}
    (he : PreservesRelation e) (hf : PreservesRelation f) : PreservesRelation (e.trans f) := by
  intro x y
  simpa using (hf (x ≫ e.hom) (y ≫ e.hom)).trans (he x y)

variable [HasEqualizers C]

/-- Every automorphism of an internally well-founded extensional graph has identity vertex map.
Internal induction is applied to the equalizer subobject of the vertex map and the identity.
In well-pointed categories this is the source's lemma; its generality here is derived from
the global-element definitions above.

Source: [M. Shulman, *Comparing material and structural set theories*
(§8, Lemma 8.15)][shulman2018materialStructural]. -/
theorem hom_eq_id (hwell : G.IsWellFounded) (hext : G.IsExtensional)
    (e : G.vertices ≅ G.vertices) (he : PreservesRelation e) : e.hom = 𝟙 G.vertices := by
  have hfixed : G.IsInductive (equalizerSubobject e.hom (𝟙 G.vertices)) := by
    intro x hx
    apply (equalizerSubobject_factors_iff e.hom (𝟙 G.vertices) x).mpr
    simp only [Category.comp_id]
    apply hext
    intro z
    constructor
    · intro hz
      have hz' : G.Rel (z ≫ e.inv) x := by
        simpa using (he (z ≫ e.inv) x).mp (by simpa using hz)
      have hfix := (equalizerSubobject_factors_iff e.hom (𝟙 G.vertices) _).mp (hx _ hz')
      simp only [Category.comp_id] at hfix
      have hzfix : z = z ≫ e.inv := by simpa using hfix
      simpa only [← hzfix] using hz'
    · intro hz
      have hfix := (equalizerSubobject_factors_iff e.hom (𝟙 G.vertices) z).mp (hx z hz)
      simp only [Category.comp_id] at hfix
      simpa only [hfix] using (he z x).mpr hz
  have htop := hwell _ hfixed
  have : IsIso (equalizer.ι e.hom (𝟙 G.vertices)) :=
    (Subobject.isIso_iff_mk_eq_top _).mpr htop
  exact eq_of_epi_equalizer

/-- The only relation-preserving automorphism of an internally well-founded extensional graph
is the identity isomorphism.

Source: [M. Shulman, *Comparing material and structural set theories*
(§8, Lemma 8.15)][shulman2018materialStructural]. -/
theorem iso_eq_refl (hwell : G.IsWellFounded) (hext : G.IsExtensional)
    (e : G.vertices ≅ G.vertices) (he : PreservesRelation e) : e = Iso.refl G.vertices := by
  apply Iso.ext
  exact hom_eq_id hwell hext e he

/-- Parallel relation-preserving isomorphisms from a well-founded extensional graph are equal.
The target graph need not separately be assumed well-founded or extensional.
The source states the result for two well-founded extensional graphs; the weaker hypotheses
on the target and the generality beyond well-pointed categories are derived here.

Source: [M. Shulman, *Comparing material and structural set theories*
(§8, Lemma 8.15)][shulman2018materialStructural]. -/
theorem iso_unique (hwell : G.IsWellFounded) (hext : G.IsExtensional)
    (e f : G.vertices ≅ H.vertices) (he : PreservesRelation e) (hf : PreservesRelation f) :
    e = f := by
  have h := hom_eq_id hwell hext (e.trans f.symm) (he.trans hf.symm)
  apply Iso.ext
  have h' := congrArg (fun k => k ≫ f.hom) h
  simpa using h'

end InternalGraph

end CategoryTheory.StructuralSetTheory
