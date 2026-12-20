/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.CoefficientTransport

/-!
# Native maps of coefficient complex isomorphisms

The existing componentwise coefficient isomorphism has the hom and inverse of
the native mapped coefficient transformations. Its naturality and composition
laws therefore retain the original cochain maps. Applying homology gives the
same coefficient readers used by ordinary right-derived computing charts.

The coefficient isomorphism is an original natural isomorphism of additive
functors. No derived isomorphism or agreement of computing charts is an input.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

universe uC vC uD vD uι

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  {ι : Type uι} {c : ComplexShape ι}

/-- The componentwise coefficient chart has the native mapped hom. -/
theorem coefficientComplexIso_hom_eq_mapHomologicalComplex
    (e : F ≅ G) (K : HomologicalComplex C c) :
    (coefficientComplexIso e K).hom = (e.hom.mapHomologicalComplex c).app K := by
  ext i
  rfl

/-- Its inverse is the native mapped inverse coefficient transformation. -/
theorem coefficientComplexIso_inv_eq_mapHomologicalComplex
    (e : F ≅ G) (K : HomologicalComplex C c) :
    (coefficientComplexIso e K).inv = (e.inv.mapHomologicalComplex c).app K := by
  ext i
  rfl

/-- Coefficient chart homs respect the original cochain morphism. -/
@[reassoc]
theorem coefficientComplexIso_hom_naturality
    (e : F ≅ G) {K L : HomologicalComplex C c} (φ : K ⟶ L) :
    (F.mapHomologicalComplex c).map φ ≫ (coefficientComplexIso e L).hom =
      (coefficientComplexIso e K).hom ≫ (G.mapHomologicalComplex c).map φ := by
  rw [coefficientComplexIso_hom_eq_mapHomologicalComplex,
    coefficientComplexIso_hom_eq_mapHomologicalComplex]
  exact (e.hom.mapHomologicalComplex c).naturality φ

/-- The native inverse coefficient map respects the same cochain morphism. -/
@[reassoc]
theorem coefficientComplexIso_inv_naturality
    (e : F ≅ G) {K L : HomologicalComplex C c} (φ : K ⟶ L) :
    (G.mapHomologicalComplex c).map φ ≫ (coefficientComplexIso e L).inv =
      (coefficientComplexIso e K).inv ≫ (F.mapHomologicalComplex c).map φ := by
  rw [coefficientComplexIso_inv_eq_mapHomologicalComplex,
    coefficientComplexIso_inv_eq_mapHomologicalComplex]
  exact (e.inv.mapHomologicalComplex c).naturality φ

/-- The original identity coefficient gives the identity complex chart. -/
@[simp]
theorem coefficientComplexIso_refl (K : HomologicalComplex C c) :
    coefficientComplexIso (Iso.refl F) K =
      Iso.refl ((F.mapHomologicalComplex c).obj K) := by
  apply Iso.ext
  ext i
  rfl

/-- Reversing the original coefficient isomorphism reverses its complex chart. -/
@[simp]
theorem coefficientComplexIso_symm (e : F ≅ G) (K : HomologicalComplex C c) :
    (coefficientComplexIso e K).symm = coefficientComplexIso e.symm K := by
  apply Iso.ext
  ext i
  rfl

/-- The coefficient chart respects composition of original natural isomorphisms. -/
theorem coefficientComplexIso_trans
    {H : C ⥤ D} [H.Additive] (e : F ≅ G) (e' : G ≅ H)
    (K : HomologicalComplex C c) :
    coefficientComplexIso (e ≪≫ e') K =
      coefficientComplexIso e K ≪≫ coefficientComplexIso e' K := by
  apply Iso.ext
  ext i
  rfl

/-- On homology, the chart hom is the native coefficient homology map. -/
theorem coefficientComplexIso_homology_hom_eq
    (e : F ≅ G) (K : HomologicalComplex C c) (p : ι) :
    ((HomologicalComplex.homologyFunctor D c p).mapIso (coefficientComplexIso e K)).hom =
      (HomologicalComplex.homologyFunctor D c p).map
        ((e.hom.mapHomologicalComplex c).app K) := by
  change (HomologicalComplex.homologyFunctor D c p).map (coefficientComplexIso e K).hom = _
  rw [coefficientComplexIso_hom_eq_mapHomologicalComplex]

/-- The inverse homology chart is computed by the original inverse coefficients. -/
theorem coefficientComplexIso_homology_inv_eq
    (e : F ≅ G) (K : HomologicalComplex C c) (p : ι) :
    ((HomologicalComplex.homologyFunctor D c p).mapIso (coefficientComplexIso e K)).inv =
      (HomologicalComplex.homologyFunctor D c p).map
        ((e.inv.mapHomologicalComplex c).app K) := by
  change (HomologicalComplex.homologyFunctor D c p).map (coefficientComplexIso e K).inv = _
  rw [coefficientComplexIso_inv_eq_mapHomologicalComplex]

/-- The homology chart hom retains naturality in the original cochain map. -/
@[reassoc]
theorem coefficientComplexIso_homology_hom_naturality
    (e : F ≅ G) {K L : HomologicalComplex C c} (φ : K ⟶ L) (p : ι) :
    (HomologicalComplex.homologyFunctor D c p).map ((F.mapHomologicalComplex c).map φ) ≫
        ((HomologicalComplex.homologyFunctor D c p).mapIso (coefficientComplexIso e L)).hom =
      ((HomologicalComplex.homologyFunctor D c p).mapIso (coefficientComplexIso e K)).hom ≫
        (HomologicalComplex.homologyFunctor D c p).map ((G.mapHomologicalComplex c).map φ) := by
  let H := HomologicalComplex.homologyFunctor D c p
  change H.map ((F.mapHomologicalComplex c).map φ) ≫ H.map (coefficientComplexIso e L).hom =
    H.map (coefficientComplexIso e K).hom ≫ H.map ((G.mapHomologicalComplex c).map φ)
  rw [← H.map_comp, ← H.map_comp, coefficientComplexIso_hom_naturality]

/-- The inverse homology reader is natural in that same original map. -/
@[reassoc]
theorem coefficientComplexIso_homology_inv_naturality
    (e : F ≅ G) {K L : HomologicalComplex C c} (φ : K ⟶ L) (p : ι) :
    (HomologicalComplex.homologyFunctor D c p).map ((G.mapHomologicalComplex c).map φ) ≫
        ((HomologicalComplex.homologyFunctor D c p).mapIso (coefficientComplexIso e L)).inv =
      ((HomologicalComplex.homologyFunctor D c p).mapIso (coefficientComplexIso e K)).inv ≫
        (HomologicalComplex.homologyFunctor D c p).map ((F.mapHomologicalComplex c).map φ) := by
  let H := HomologicalComplex.homologyFunctor D c p
  change H.map ((G.mapHomologicalComplex c).map φ) ≫ H.map (coefficientComplexIso e L).inv =
    H.map (coefficientComplexIso e K).inv ≫ H.map ((F.mapHomologicalComplex c).map φ)
  rw [← H.map_comp, ← H.map_comp, coefficientComplexIso_inv_naturality]

end CategoryTheory.Functor
