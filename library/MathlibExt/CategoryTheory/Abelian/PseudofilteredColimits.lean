/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/RingTheory/Ideal/AssociatedPrime/Colimits.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Upstream project authors: Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import MathlibExt.CategoryTheory.Filtered.SpanCocones

/-!
# Exact colimits over pseudofiltered categories
-/

@[expose] public noncomputable section

universe w v u u₁ v₁

open CategoryTheory CategoryTheory.Limits

section Pseudofiltered


/-- A connected category in which every span can be completed to a commutative square and every
pair of parallel morphisms can be coequalized is filtered. -/
private lemma isFiltered_of_isPreconnected {K : Type u₁} [Category.{v₁} K] [IsPreconnected K]
    [Nonempty K]
    (hspan : ∀ ⦃x y z : K⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : K) (c : y ⟶ t) (d : z ⟶ t),
      a ≫ c = b ≫ d)
    (hpar : ∀ ⦃x y : K⦄ (a b : x ⟶ y), ∃ (z : K) (c : y ⟶ z), a ≫ c = b ≫ c) : IsFiltered K where
  cocone_objs x y := exists_cocone_of_zigzag hspan (isPreconnected_zigzag x y)
  cocone_maps := hpar

/-- The objects of a connected component are closed under zigzags. -/
private lemma objectProperty_of_zigzag {K : Type u₁} [Category.{v₁} K]
    {j : ConnectedComponents K} {x t : K} (hx : j.objectProperty x) (h : Zigzag x t) :
    j.objectProperty t :=
  (Quotient.sound' h.symm).trans hx

/-- Each connected component of a category in which every span can be completed to a commutative
square and every pair of parallel morphisms can be coequalized is filtered. -/
private lemma isFiltered_component {K : Type u₁} [Category.{v₁} K]
    (hspan : ∀ ⦃x y z : K⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : K) (c : y ⟶ t) (d : z ⟶ t),
      a ≫ c = b ≫ d)
    (hpar : ∀ ⦃x y : K⦄ (a b : x ⟶ y), ∃ (z : K) (c : y ⟶ z), a ≫ c = b ≫ c)
    (j : ConnectedComponents K) : IsFiltered j.Component := by
  refine isFiltered_of_isPreconnected (fun x y z a b ↦ ?_) (fun x y a b ↦ ?_)
  · obtain ⟨t, c, d, hcd⟩ := hspan a.hom b.hom
    exact ⟨⟨t, objectProperty_of_zigzag y.property (.of_hom c)⟩, ObjectProperty.homMk c,
      ObjectProperty.homMk d, ObjectProperty.hom_ext _ (by simpa using hcd)⟩
  · obtain ⟨t, c, hc⟩ := hpar a.hom b.hom
    exact ⟨⟨t, objectProperty_of_zigzag y.property (.of_hom c)⟩, ObjectProperty.homMk c,
      ObjectProperty.hom_ext _ (by simpa using hc)⟩

variable {C : Type u} [Category.{v} C]

/-- If `colim : (K ⥤ C) ⥤ C` preserves monomorphisms, then `colimMap φ` is a monomorphism as soon
as every component of `φ` is. -/
private lemma mono_colimMap {K : Type u₁} [Category.{v₁} K] [HasColimitsOfShape K C]
    [(colim (J := K) (C := C)).PreservesMonomorphisms] {X₁ X₂ : K ⥤ C} (φ : X₁ ⟶ X₂)
    (hφ : ∀ k, Mono (φ.app k)) : Mono (colimMap φ) :=
  MorphismProperty.colimMap (W := MorphismProperty.monomorphisms C) φ hφ

section Sigma

variable {I : Type w} {D : I → Type w} [∀ i, Category.{w} (D i)] {X₁ X₂ : (Σ i, D i) ⥤ C}

variable (X : (Σ i, D i) ⥤ C) [HasColimit X] [∀ i, HasColimit (Sigma.incl i ⋙ X)]
  [HasCoproduct fun i ↦ colimit (Sigma.incl i ⋙ X)]

/-- A colimit over a disjoint union of categories is the coproduct of the colimits over the
summands: the comparison maps `colimit.pre X (Sigma.incl i)` assemble into an isomorphism
`∐ i, colimit (Sigma.incl i ⋙ X) ≅ colimit X`. -/
@[simps hom]
private noncomputable def sigmaColimitIso :
    (∐ fun i ↦ colimit (Sigma.incl i ⋙ X)) ≅ colimit X where
  hom := Limits.Sigma.desc fun i ↦ colimit.pre X (Sigma.incl i)
  inv := colimit.desc X (Cocone.mk _
    { app := fun p ↦ colimit.ι (Sigma.incl p.1 ⋙ X) p.2 ≫
        Sigma.ι (fun i ↦ colimit (Sigma.incl i ⋙ X)) p.1
      naturality := by
        rintro ⟨i, x⟩ ⟨-, y⟩ ⟨f⟩
        simpa using colimit.w_assoc (Sigma.incl i ⋙ X) f
          (Sigma.ι (fun i ↦ colimit (Sigma.incl i ⋙ X)) i) })
  hom_inv_id := by
    ext i x
    simp only [Sigma.ι_comp_desc_assoc, colimit.ι_pre_assoc, colimit.ι_desc, Category.comp_id]
    rfl
  inv_hom_id := by
    ext ⟨i, x⟩
    simp only [colimit.ι_desc_assoc, Category.comp_id]
    exact (Category.assoc ..).trans <| (whisker_eq (colimit.ι (Sigma.incl i ⋙ X) x)
      (Sigma.ι_comp_desc _ i)).trans (colimit.ι_pre X (Sigma.incl i) x)

variable [∀ i, HasColimit (Sigma.incl i ⋙ X₁)] [∀ i, HasColimit (Sigma.incl i ⋙ X₂)]
  [HasCoproduct fun i ↦ colimit (Sigma.incl i ⋙ X₁)]
  [HasCoproduct fun i ↦ colimit (Sigma.incl i ⋙ X₂)] [HasColimit X₁] [HasColimit X₂]

/-- `sigmaColimitIso` is natural: under it, `colimMap φ` becomes the coproduct of the maps induced
on the colimits over the summands. -/
private lemma sigmaMap_comp_sigmaColimitIso_hom (φ : X₁ ⟶ X₂) :
    (Limits.Sigma.map fun i ↦ colimMap (Functor.whiskerLeft (Sigma.incl i) φ)) ≫
      (sigmaColimitIso X₂).hom = (sigmaColimitIso X₁).hom ≫ colimMap φ := by
  ext i x
  simp only [sigmaColimitIso_hom, Sigma.ι_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
    ι_colimMap_assoc, colimit.ι_pre, colimit.ι_pre_assoc, ι_colimMap, Functor.whiskerLeft_app]

/-- Taking the colimit over a disjoint union of categories preserves monomorphisms as soon as
taking it over each summand and over the discrete category of the index set does. -/
private lemma preservesMonomorphisms_colim_sigma [HasPullbacks C] [HasColimitsOfSize.{w, w} C]
    [∀ i, (colim (J := D i) (C := C)).PreservesMonomorphisms]
    [(colim (J := Discrete I) (C := C)).PreservesMonomorphisms] :
    (colim (J := Σ i, D i) (C := C)).PreservesMonomorphisms where
  preserves {X₁ X₂} φ hφ := by
    have happ := (NatTrans.mono_iff_mono_app φ).1 hφ
    have : Mono (Limits.Sigma.map fun i ↦ colimMap (Functor.whiskerLeft (Sigma.incl i) φ)) :=
      mono_colimMap (K := Discrete I) _ fun k ↦ mono_colimMap _ fun _ ↦ happ _
    have key : colimMap φ = (sigmaColimitIso X₁).inv ≫
        (Limits.Sigma.map fun i ↦ colimMap (Functor.whiskerLeft (Sigma.incl i) φ)) ≫
          (sigmaColimitIso X₂).hom := by
      rw [sigmaMap_comp_sigmaColimitIso_hom φ, Iso.inv_hom_id_assoc]
    rw [colim_map, key]
    infer_instance

/-- Colimits over a disjoint union of filtered categories are exact in an abelian category with
exact filtered colimits. -/
private lemma hasExactColimitsOfShape_sigma [Abelian C] [HasColimitsOfSize.{w, w} C]
    [AB5OfSize.{w, w} C] [∀ i, IsFiltered (D i)] : HasExactColimitsOfShape (Σ i, D i) C := by
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  have : AB4OfSize.{w} C := AB4.of_AB5 C
  have : (colim (J := Σ i, D i) (C := C)).PreservesMonomorphisms :=
    preservesMonomorphisms_colim_sigma
  exact hasExactColimitsOfShape_of_preservesMono C _

end Sigma

end Pseudofiltered

/-- Let `J` be an index category satisfying the assumptions of Stacks 002X: every span
`y ← x → z` is completed by some commutative square, and every pair of parallel morphisms
`a b : x ⟶ y` is coequalized by some `c : y ⟶ z`. Then taking colimits of diagrams over `J` in an
abelian category with exact filtered colimits is exact. -/

theorem CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered {C : Type u}
    [Category.{v} C] [Abelian C] [Limits.HasColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
    {J : Type w} [Category.{w} J]
    (hspan : ∀ ⦃x y z : J⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : J) (c : y ⟶ t) (d : z ⟶ t),
      a ≫ c = b ≫ d)
    (hpar : ∀ ⦃x y : J⦄ (a b : x ⟶ y), ∃ (z : J) (c : y ⟶ z), a ≫ c = b ≫ c) :
    HasExactColimitsOfShape J C := by
  have : ∀ j : ConnectedComponents J, IsFiltered j.Component :=
    isFiltered_component hspan hpar
  have : HasExactColimitsOfShape (Decomposed J) C := hasExactColimitsOfShape_sigma
  exact HasExactColimitsOfShape.of_domain_equivalence C decomposedEquiv

end
