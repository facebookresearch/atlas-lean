/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The induced enrichment adapts the full subcategory construction in
`MathlibExt/CategoryTheory/DGSource/DGFullSubcategory.lean` (Tau Ceti).
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Tau Ceti contributors
-/
module

public import MathlibExt.Condensed.PerfectoidSolidCoefficientModels
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Triangulated.Generators
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import MathlibExt.HomologicalAlgebra.InjectiveSingleHom

/-!
# Small DG models of completed integral generators

The thick hull of a profinite-indexed family of derived condensed modules admits a small
model with the full mapping complexes of K-injective representatives. Applied to the completed
analytic generators over a perfectoid plus ring, this gives the integral compact model.

The change of site adapts `moduleInjectives` in `AdicDerivedCompactSupportsModuleInjectives`.
The enrichment adapts `DGFullSubcategory` to a family indexed in a smaller universe.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MathlibExt.Condensed.GeometricScalarRestriction MathlibExt.Condensed.SolidAnalyticModules
open MathlibExt.Condensed.TopologicalRings MathlibExt.Condensed.AdicSolidGenerators
open MathlibExt.Condensed.GeometricDGModules
open MathlibExt.HomologicalAlgebra.InjectiveSingleHom.DerivedCategory
open MathlibExt.DGSource

attribute [local instance] HasDerivedCategory.standard

namespace MathlibExt.Condensed.GeometricDGModules

section Smallness

open CategoryTheory.ObjectProperty

universe w v u

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [LocallySmall.{w} D]

-- With the end terms fixed, the connecting morphism determines the middle term up to iso.
private theorem smallExtensions (P Q : ObjectProperty D)
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms]
    [ObjectProperty.EssentiallySmall.{w} P] [ObjectProperty.EssentiallySmall.{w} Q] :
    ObjectProperty.EssentiallySmall.{w} (P.extensionProduct Q) := by
  obtain ⟨P₀, _, hP⟩ := ObjectProperty.EssentiallySmall.exists_small.{w} P
  obtain ⟨Q₀, _, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small.{w} Q
  rw [hP, hQ, extensionProduct_isoClosure_left, extensionProduct_isoClosure_right]
  let I := Σ Y : Subtype P₀, Σ Z : Subtype Q₀, Z.val ⟶ Y.val⟦(1 : ℤ)⟧
  choose M f g d using fun i : I ↦ distinguished_cocone_triangle₂ i.2.2
  refine ⟨ofObj M, inferInstance, ?_⟩
  rintro X ⟨Y, Z, a, b, c, hT, hY, hZ⟩
  let i : I := ⟨⟨Y, hY⟩, ⟨Z, hZ⟩, c⟩
  exact ⟨_, ofObj_apply M i, ⟨Triangle.π₂.mapIso
    (isoTriangleOfIso₁₃ _ _ hT (d i) (Iso.refl _) (Iso.refl _) (by simp [i]))⟩⟩

private theorem smallEnvelope (P : ObjectProperty D) [ObjectProperty.EssentiallySmall.{w} P] :
    ObjectProperty.EssentiallySmall.{w} P.triangEnvelope := by
  have shifts : ObjectProperty.EssentiallySmall.{w} (P.shiftClosure ℤ) := by
    apply ObjectProperty.EssentiallySmall.of_le (Q := ⨆ n : ℤ, P.map (shiftFunctor D n))
    rintro X ⟨Y, n, e, hY⟩
    exact le_iSup (fun n : ℤ ↦ P.map (shiftFunctor D n)) n X ⟨Y, hY, ⟨e.symm⟩⟩
  have base : ObjectProperty.EssentiallySmall.{w}
      (P.shiftClosure ℤ).binaryProductsClosure.retractClosure := by infer_instance
  have step (n : ℕ) : ObjectProperty.EssentiallySmall.{w} (P.triangEnvelopeIter n) := by
    induction n with
    | zero => rw [triangEnvelopeIter_zero]; exact base
    | succ n ih =>
      rw [triangEnvelopeIter_succ]
      have := smallExtensions.{w} (P.shiftClosure ℤ).binaryProductsClosure.retractClosure
        (P.triangEnvelopeIter n)
      infer_instance
  unfold triangEnvelope
  infer_instance

end Smallness

variable (A : Type 1) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

-- On the equivalent small site, the site and the section modules have the same universe.
private theorem geometricGrothendieck : IsGrothendieckAbelian.{1} (GeometricModules A) := by
  let e : CompHaus.{0} ≌ AsSmall.{1} CompHaus.{0} := AsSmall.equiv
  let J := coherentTopology CompHaus.{0}
  let K := e.inverse.inducedTopology J
  let R := ringSheaf A
  let S := (e.inverse.sheafPushforwardContinuous RingCat.{1} K J).obj R
  let φ : R ⟶ (e.functor.sheafPushforwardContinuous RingCat.{1} J K).obj S :=
    ⟨Functor.whiskerRight (NatTrans.op e.unitInv) R.obj⟩
  let ψ : S ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{1} K J).obj R := 𝟙 S
  apply IsGrothendieckAbelian.of_equivalence (C := SheafOfModules.{1} S)
  refine SheafOfModules.pushforwardPushforwardEquivalence e φ ψ ?_ ?_
  · ext1
    funext U
    change R.obj.map (e.inverse.map (e.counit.app U.unop)).op =
      𝟙 _ ≫ R.obj.map (e.unitInv.app (e.inverse.obj U.unop)).op
    rw [Category.id_comp, e.unitInv_app_inverse]
  · ext1
    funext U
    change R.obj.map (e.unitInv.app U.unop).op ≫ 𝟙 _ ≫ R.obj.map (e.unit.app U.unop).op = 𝟙 _
    rw [Category.id_comp, ← Functor.map_comp, ← op_comp, e.unitIso_hom_inv_id_app U.unop]
    exact R.obj.map_id U

private theorem hasRepresentative (K : GeometricDerived A) :
    ∃ X : InjectiveCochains A, Nonempty (DerivedCategory.Q.obj X.obj ≅ K) := by
  have := geometricGrothendieck A
  obtain ⟨I, f, hI, hf⟩ :=
    CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian.{1}
      (GeometricModules A) (DerivedCategory.Q.objPreimage K)
  have : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mpr hf
  exact ⟨⟨I, hI⟩, ⟨(asIso (DerivedCategory.Q.map f)).symm ≪≫
    DerivedCategory.Q.objObjPreimageIso K⟩⟩

private theorem geometricLocallySmall : LocallySmall.{1} (GeometricDerived A) where
  hom_small X Y := by
    obtain ⟨I, ⟨e⟩⟩ := hasRepresentative A Y
    have : I.obj.IsKInjective := I.property
    let e' := Iso.homCongr (DerivedCategory.Q.objObjPreimageIso X) e
    exact small_of_surjective (e'.surjective.comp
      (Q_map_surjective_of_isKInjective (DerivedCategory.Q.objPreimage X) I.obj))

variable (G : Profinite.{0} → GeometricDerived A)

private theorem hullRepresentatives :
    ∃ (ι : Type 1) (R : ι → InjectiveCochains A),
      (∀ i, FiniteHull A G (DerivedCategory.Q.obj (R i).obj)) ∧
      ∀ K, FiniteHull A G K → ∃ i, Nonempty (DerivedCategory.Q.obj (R i).obj ≅ K) := by
  let H : ObjectProperty (GeometricDerived A) := FiniteHull A G
  have : H.IsStableUnderRetracts := by
    constructor
    intro X Y r hY P gen zero shift cone retract
    exact retract X Y r.i r.r r.retract (hY P gen zero shift cone retract)
  have := geometricLocallySmall A
  let P := (ObjectProperty.ofObj G).triangEnvelope
  have : ObjectProperty.EssentiallySmall.{1} (ObjectProperty.ofObj G) :=
    ⟨ObjectProperty.ofObj G, inferInstance, ObjectProperty.le_isoClosure _⟩
  have : ObjectProperty.EssentiallySmall.{1} P := smallEnvelope.{1} (ObjectProperty.ofObj G)
  have : ObjectProperty.EssentiallySmall.{1} H := by
    apply ObjectProperty.EssentiallySmall.of_le (Q := P)
    intro K hK
    exact hK P (fun T ↦ (ObjectProperty.ofObj G).le_triangEnvelope _ ⟨T⟩)
      (fun _ h ↦ P.prop_of_isZero h) (fun X n ↦ P.le_shift n X)
      P.ext_of_isTriangulatedClosed₃ (fun _ _ i r h ↦ P.prop_of_retract ⟨i, r, h⟩)
  -- Select from H itself, not from the ambient envelope used to bound its size.
  obtain ⟨ι, X, hX⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{1} H
  choose R e using fun i ↦ hasRepresentative A (X i)
  refine ⟨ι, R, ?_, ?_⟩
  · intro i
    change H _
    rw [hX]
    exact ⟨_, ⟨i⟩, e i⟩
  · intro K hK
    change H K at hK
    rw [hX] at hK
    obtain ⟨_, ⟨i⟩, ⟨eK⟩⟩ := hK
    exact ⟨i, ⟨(e i).some ≪≫ eK.symm⟩⟩

/-- For a topological commutative ring `A` and a family `G` of derived condensed `A`-modules
indexed by profinite sets, a small DG model of their thick hull. Its realization in K-injective
complexes acts by the identity on each Hom complex. -/
public def CompactDGModel.ofGenerators : CompactDGModel A G := by
  let ι := (hullRepresentatives A G).choose
  let R : ι → InjectiveCochains A := (hullRepresentatives A G).choose_spec.choose
  let V := CochainComplex (ModuleCat.{1} A) ℤ
  letI cat : DGCategory A ι :=
    { Hom i j := dgHomComplex A (R i) (R j)
      id i := eId V (R i)
      comp i j k := eComp V (R i) (R j) (R k)
      id_comp i j := e_id_comp V (R i) (R j)
      comp_id i j := e_comp_id V (R i) (R j)
      assoc i j k l := e_assoc V (R i) (R j) (R k) (R l) }
  exact
    { objects := ι
      category := cat
      realization := { obj := R, map _ _ := 𝟙 _ }
      quasi_fully_faithful i j := by
        change QuasiIso (𝟙 (dgHomComplex A (R i) (R j)))
        infer_instance
      image := (hullRepresentatives A G).choose_spec.choose_spec.1
      covers := (hullRepresentatives A G).choose_spec.choose_spec.2 }

end MathlibExt.Condensed.GeometricDGModules

namespace WantedExt.AlgebraicGeometry.SolidAlmostCoefficients

open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.Condensed.PerfectoidSolidCoefficientModels

-- Keep the geometric hypotheses of the integral interface. Once L and C are given,
-- forming the model of their generators needs neither nontriviality, the adic and finiteness
-- conditions on I, nor completeness of the unit: `ofGenerators` applies to any family.
set_option linter.unusedVariables false in
/-- Let $p$ be a prime, $(R, R^+)$ a perfectoid pair with $R \neq 0$, $E$ the given derived
restriction data, $L$ an analytic reflection, $I$ a finitely generated ideal of $R^+$ such that
$R^+$ carries the $I$-adic topology and is $I$-adically complete, and $C$ a reflection onto derived
$I$-complete objects; assume that the unit object $R^+$ is analytically complete and $I$-complete.
Then there is a small DG model of the completed compact objects (`CompactDGModel`): a small DG
category with a quasi-fully faithful DG functor to K-injective complexes of condensed $R^+$-modules
whose images are, up to isomorphism in the derived category, exactly the objects of the thick
subcategory generated by the completed analytic generators $C(L(R^+[S]))$, $S$ profinite. -/
@[expose] public def completedIntegralCompactModel
    (p : ℕ) [Fact p.Prime] (P : PerfectoidPair p) [Nontrivial P.ring]
    (E : RestrictionInput (IntegralRing p P) ⊤)
    (L : AnalyticReflection (IntegralRing p P) ⊤ E)
    (I : Ideal (IntegralRing p P)) (hAdic : IsAdic I)
    [IsAdicComplete I (IntegralRing p P)] (hFinite : I.FG)
    (C : CompletionModel (IntegralRing p P) I)
    (hUnitAnalytic : IsAnalyticComplete (IntegralRing p P) ⊤ E
      (unitObject (IntegralRing p P)))
    (hUnitComplete : IsComplete (IntegralRing p P) I
      (unitObject (IntegralRing p P))) :
    IntegralCompactModel p P E L I C :=
  CompactDGModel.ofGenerators (IntegralRing p P) (completedGenerator (IntegralRing p P) ⊤ E L I C)

end WantedExt.AlgebraicGeometry.SolidAlmostCoefficients
