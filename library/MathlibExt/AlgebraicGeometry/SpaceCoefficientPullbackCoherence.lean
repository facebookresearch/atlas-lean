/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperCoefficientFunctorMaps
public import MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

/-!
# Native algebraic-space pullback units and composition

Raw coherence is fixed by the actual ModulePullbackSource units on
every chart and every compatible chart triple. Cochain coherence is
fixed termwise by those same raw maps. Derived coherence is normalized
on EVERY source complex by the original total-left-derived counit.
These maps operate on the original X_A family spaces and coefficient
scheme arrows. They supply the source normalization for ordinary
complexes groupoid identity, composition and coefficient transport.

Source: Stacks 03G8/06YY/0DLD/0DLE, and Toën--Vaquié
arXiv:math/0503269v5 Section 3.5. Native source notices remain.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SpaceCoefficientPullbackCoherence

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u
variable [SourceTheory.{u}]
attribute [local instance] HasDerivedCategory.standard

/-- The actual source identity chart square. Its commutativity
`U.map ≫ 𝟙 X = represented.map (𝟙 U.scheme) ≫ U.map` is proved, not an input. -/
def identityPullbackChart {X : SourceSpace.{u}} (U : EtaleChart X) : PullbackChart (𝟙 X) where
  source := U
  target := U
  schemeMap := 𝟙 U.scheme
  commutes := by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact Category.comp_id U.map

/-- Native chart squares compose through their actual shared middle chart. The composite square
commutes by the two given squares, so its commutativity is proved, not an input. -/
def composePullbackCharts {X Y Z : SourceSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (P : PullbackChart f) (Q : PullbackChart g) (h : P.target = Q.source) :
    PullbackChart (f ≫ g) :=
  ⟨P.source, Q.target, P.schemeMap ≫ eqToHom (congrArg EtaleChart.scheme h) ≫ Q.schemeMap, by
    obtain ⟨Ps, Pt, Pm, Pc⟩ := P
    obtain ⟨Qs, Qt, Qm, Qc⟩ := Q
    dsimp only at h ⊢
    subst h
    simp only [eqToHom_refl, Category.id_comp, Functor.map_comp, Category.assoc]
    rw [← Qc, ← Category.assoc, ← Pc, Category.assoc]
    rfl⟩

/-- Coherence concerns the original all-chart module inverse image and its actual derivation.
No unrelated functor or derived comparison equivalence is a constructor input, and neither are the
identity and composite chart squares, which commute by proof. -/
structure SpacePullbackCoherence (P : PullbackSystem.{u}) where
  rawIdentity : ∀ X : SourceSpace.{u}, (P.module (𝟙 X)).functor ≅ 𝟭 (Modules X)
  rawIdentityUnit : ∀ (X : SourceSpace.{u}) (M : Modules X) (U : EtaleChart X) (m : M.val.obj (op U)),
    (((rawIdentity X).hom.app M).val.app (op U)).hom
      (((P.module (𝟙 X)).unit M).map (identityPullbackChart U) m) = m
  rawComposition : ∀ {X Y Z : SourceSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    (P.module g).functor ⋙ (P.module f).functor ≅ (P.module (f ≫ g)).functor
  rawCompositionUnit : ∀ {X Y Z : SourceSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Modules Z) (a : PullbackChart f) (b : PullbackChart g) (h : a.target = b.source)
    (m : M.val.obj (op b.target)),
    HEq
      (((rawComposition f g).hom.app M).val.app (op a.source)
        (((P.module f).unit ((P.module g).functor.obj M)).map a
          (cast (congrArg (fun U : EtaleChart Y =>
            ↥(((P.module g).functor.obj M).val.obj (op U))) h.symm)
            (((P.module g).unit M).map b m))))
      (((P.module (f ≫ g)).unit M).map (composePullbackCharts a b h) m)
  complexIdentity : ∀ X : SourceSpace.{u},
    (P.module (𝟙 X)).functor.mapHomologicalComplex (.up ℤ) ≅
      𝟭 (CochainComplex (Modules X) ℤ)
  complexIdentity_normalized : ∀ (X : SourceSpace.{u}) (K : CochainComplex (Modules X) ℤ) (n : ℤ),
    ((complexIdentity X).hom.app K).f n = (rawIdentity X).hom.app (K.X n)
  complexComposition : ∀ {X Y Z : SourceSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    (P.module g).functor.mapHomologicalComplex (.up ℤ) ⋙
      (P.module f).functor.mapHomologicalComplex (.up ℤ) ≅
    (P.module (f ≫ g)).functor.mapHomologicalComplex (.up ℤ)
  complexComposition_normalized : ∀ {X Y Z : SourceSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (K : CochainComplex (Modules Z) ℤ) (n : ℤ),
    ((complexComposition f g).hom.app K).f n = (rawComposition f g).hom.app (K.X n)
  identity : ∀ X : SourceSpace.{u}, pull P (𝟙 X) ≅ 𝟭 (Derived X)
  identity_normalized : ∀ X : SourceSpace.{u},
    Functor.whiskerLeft DerivedCategory.Q (identity X).hom ≫
      (Functor.rightUnitor DerivedCategory.Q).hom =
    pullCounit P (𝟙 X) ≫ Functor.whiskerRight (complexIdentity X).hom DerivedCategory.Q ≫
      (Functor.leftUnitor DerivedCategory.Q).hom
  composition : ∀ {X Y Z : SourceSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    pull P g ⋙ pull P f ≅ pull P (f ≫ g)
  composition_normalized : ∀ {X Y Z : SourceSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    (Functor.associator DerivedCategory.Q (pull P g) (pull P f)).hom ≫
      Functor.whiskerLeft DerivedCategory.Q (composition f g).hom ≫ pullCounit P (f ≫ g) =
    Functor.whiskerRight (pullCounit P g) (pull P f) ≫
      (Functor.associator ((P.module g).functor.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q (pull P f)).hom ≫
      Functor.whiskerLeft ((P.module g).functor.mapHomologicalComplex (.up ℤ)) (pullCounit P f) ≫
      (Functor.associator ((P.module g).functor.mapHomologicalComplex (.up ℤ))
        ((P.module f).functor.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q).inv ≫
      Functor.whiskerRight (complexComposition f g).hom DerivedCategory.Q

open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
  MathlibExt.AlgebraicGeometry.ProperCoefficientFunctorMaps in
/-- The coefficient identity uses the geometric arrow equality
`coefficientGeometricArrow D B (𝟙 A) = 𝟙 _`, proved here from the functoriality of the original
coefficient Spec arrows and of the native fibre-product map (not an input), and the native derived
identity counit. -/
def coefficientIdentity (P : PullbackSystem.{u}) (C : SpacePullbackCoherence P)
    (D : ProperSpaceSituation.{u}) (B : MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels.AffineProperFamily D)
    (A : CommAlgCat.{u} B.ring) :
    pull P (MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies.coefficientGeometricArrow D B (𝟙 A)) ≅
      𝟭 (Derived (MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies.coefficientSpace D B A)) :=
  have h : coefficientGeometricArrow D B (𝟙 A) = 𝟙 (coefficientSpace D B A) := by
    have ha : coefficientArrow D B (𝟙 A) = 𝟙 _ := by
      apply nativeFamilyHom_ext D
      change Spec.map (coefficientRingArrow D B (𝟙 A)) = 𝟙 _
      rw [coefficientRingArrow_id, Spec.map_id]
    have hid : ∀ T : FamilyTest D, familyMap (𝟙 T) = 𝟙 (familySpace D T) := by
      intro T
      have hm : ∀ (h1 h2), pullback.map (sheafMap D.f) T.map (sheafMap D.f) T.map (𝟙 D.X.sheaf)
          (represented.map (𝟙 T.scheme)) (𝟙 D.Y.sheaf) h1 h2 = 𝟙 _ := by
        intro h1 h2
        apply pullback.hom_ext <;> simp
      change (D.family T.scheme T.map).identification.hom ≫ pullback.map (sheafMap D.f) T.map
        (sheafMap D.f) T.map (𝟙 D.X.sheaf) (represented.map (𝟙 T.scheme)) (𝟙 D.Y.sheaf) _ _ ≫
        (D.family T.scheme T.map).identification.inv = 𝟙 (familySpace D T).sheaf
      rw [hm, Category.id_comp, Iso.hom_inv_id]
    rw [coefficientGeometricArrow, ha, hid]
  eqToIso (congrArg (fun f => pull P f) h) ≪≫ C.identity _

open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
  MathlibExt.AlgebraicGeometry.ProperCoefficientFunctorMaps in
/-- Coefficient composition is the same native X_g then X_f composition, followed by the arrow
equality `coefficientGeometricArrow D B (f ≫ g) = coefficientGeometricArrow D B g ≫
coefficientGeometricArrow D B f`, proved here from the functoriality of the original coefficient
Spec arrows and of the native fibre-product map (not an input). -/
def coefficientComposition (P : PullbackSystem.{u}) (C : SpacePullbackCoherence P)
    (D : ProperSpaceSituation.{u}) (B : MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels.AffineProperFamily D)
    {A A' A'' : CommAlgCat.{u} B.ring} (f : A ⟶ A') (g : A' ⟶ A'') :
    pull P (MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies.coefficientGeometricArrow D B f) ⋙
      pull P (MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies.coefficientGeometricArrow D B g) ≅
    pull P (MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies.coefficientGeometricArrow D B (f ≫ g)) :=
  have h : coefficientGeometricArrow D B (f ≫ g) =
      coefficientGeometricArrow D B g ≫ coefficientGeometricArrow D B f := by
    have ha : coefficientArrow D B (f ≫ g) = coefficientArrow D B g ≫ coefficientArrow D B f := by
      apply nativeFamilyHom_ext D
      change Spec.map (coefficientRingArrow D B (f ≫ g)) =
        Spec.map (coefficientRingArrow D B g) ≫ Spec.map (coefficientRingArrow D B f)
      rw [coefficientRingArrow_comp, Spec.map_comp]
    have hcomp : ∀ {T T' T'' : FamilyTest D} (a : T ⟶ T') (b : T' ⟶ T''),
        familyMap (a ≫ b) = familyMap a ≫ familyMap b := by
      intro T T' T'' a b
      have hab : (show FamilyHom T T'' from a ≫ b).schemeMap =
          (show FamilyHom T T' from a).schemeMap ≫ (show FamilyHom T' T'' from b).schemeMap := rfl
      change _ = (D.family T.scheme T.map).identification.hom ≫ _ ≫
        (D.family T'.scheme T'.map).identification.inv ≫
        (D.family T'.scheme T'.map).identification.hom ≫ _ ≫
        (D.family T''.scheme T''.map).identification.inv
      rw [Iso.inv_hom_id_assoc]
      change (D.family T.scheme T.map).identification.hom ≫ _ ≫
        (D.family T''.scheme T''.map).identification.inv = _
      congr 1
      rw [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [hab]
    rw [coefficientGeometricArrow, ha, hcomp]
    rfl
  C.composition
      (MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies.coefficientGeometricArrow D B g)
      (MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies.coefficientGeometricArrow D B f) ≪≫
    eqToIso (congrArg (fun f => pull P f) h.symm)

end MathlibExt.AlgebraicGeometry.SpaceCoefficientPullbackCoherence
