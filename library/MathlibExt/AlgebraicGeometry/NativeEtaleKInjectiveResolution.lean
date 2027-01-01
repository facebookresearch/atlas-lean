/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeEtaleDerivedFibreModels
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution

/-!
# Native K-injective resolutions of étale coefficient complexes

The native functor takes values in the full simplicial category of K-injectives
and agrees after inclusion with the given coefficient functor on the resolved complexes.

Sources: Keller Section2; HA Section1.3.1; Bhatt--Mathew1807.04725v4,
Notation5.8.
-/

set_option autoImplicit false
public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NativeEtaleDerivedFibreModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.Opposite
open GeneralArcCoverModels GeneralEtaleCoefficientModels NativeEtaleCoefficientSourceModels
open GeneralEtaleDerivedEnhancements MathlibExt.DGSource CochainComplex.HomComplex

variable (Λ : Type) [Ring Λ]
  [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
  (X : QcqsScheme) (N : CoefficientDGOrdinarySource Λ X.scheme)
  (F : CoefficientSimplicialFunctorSource Λ X.scheme N)

-- The modules live one universe above the coefficient ring.
private theorem sheafGrothendieck : IsGrothendieckAbelian.{1} (CoefficientSheaves Λ X.scheme) := by
  let : HasLimits (ModuleCat.{1} Λ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  let : AB5 (ModuleCat.{1} Λ) :=
    { ofShape J _ _ := HasExactColimitsOfShape.domain_of_functor J
        (forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}) }
  let : IsGrothendieckAbelian.{1} (ModuleCat.{1} Λ) := {}
  let e := equivSmallModel.{1} X.scheme.Etale
  let J := X.scheme.smallEtaleTopology
  let : e.symm.inverse.IsDenseSubsite J (e.inverse.inducedTopology J) :=
    inferInstanceAs (e.functor.IsDenseSubsite J (e.inverse.inducedTopology J))
  let : HasSheafify (e.inverse.inducedTopology J) (ModuleCat.{1} Λ) :=
    e.symm.hasSheafify _ J (ModuleCat.{1} Λ)
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1, 1, 0, 2, 1} J (ModuleCat.{1} Λ)

-- The DG inclusion is opaque; its two projection lemmas determine the whole functor.
private theorem inclusion_eq {C : Type*} [DGCategory LargeInt C] (P : C → Prop) :
    DGFullSubcategory.inclusion LargeInt (P := P) =
      { obj := fun A => A.obj, map := fun _ _ => 𝟙 _ } := by
  refine EnrichedFunctor.ext _ (DGFullSubcategory.inclusion_obj LargeInt) ?_
  intro A B
  rw [DGFullSubcategory.inclusion_map, eqToHom_trans]
  rfl

/-- Native K-injective replacement retains its entire actual coefficient-source functor. -/
def native_coefficient_kinjective_resolution : KInjectiveResolutionSource Λ X N F := by
  let := sheafGrothendieck Λ X
  let R := CochainComplex.functorialKInjectiveResolution.{1} (CoefficientSheaves Λ X.scheme)
  have hR (K : CoefficientComplexes Λ X.scheme) : IsKInjective Λ (R.functor.obj K) := by
    let := R.kInjective K
    intro A hA n a ha
    exact CochainComplex.IsKInjective.eq_δ_of_cocycle (Cocycle.mk a _ rfl ha)
      (fun i => (A.exactAt_iff_isZero_homology i).mpr (hA i)) (n - 1) (by simp)
  let T := R.functor ⋙ F.functor
  letI := N.ordinary
  letI : DGCategory LargeInt (CoefficientComplexes Λ X.scheme) := N.ordinary.toEnrichedCategory
  let U (K : CoefficientComplexes Λ X.scheme) : CoefficientComplexes Λ X.scheme :=
    (ForgetEnrichment.to SSet.{1} (T.obj K)).underlying LargeInt
  have hU (K : CoefficientComplexes Λ X.scheme) : IsKInjective Λ (U K) := by
    unfold U T
    rw [Functor.comp_obj, F.objects]
    simpa only [sourceObject, ForgetEnrichment.to_of, DGSimplicialCategory.underlying_of] using hR K
  let lift (K : CoefficientComplexes Λ X.scheme) : kinjectiveSimplicialCategory Λ X N :=
    ForgetEnrichment.of SSet.{1} (C := DGSimplicialCategory LargeInt
      (DGFullSubcategory (IsKInjective (Λ := Λ) (X := X.scheme)))) (op (op ⟨U K, hU K⟩))
  let G : CoefficientComplexes Λ X.scheme ⥤ kinjectiveSimplicialCategory Λ X N :=
    { obj := lift
      map := fun f => T.map f
      map_id := T.map_id
      map_comp := T.map_comp }
  refine ⟨R.functor, R.unit, hR, R.quasiIso, G, ?_⟩
  unfold kinjectiveInclusion
  rw [inclusion_eq]
  refine _root_.CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro K L f
  change _ = 𝟙 (T.obj K) ≫ T.map f ≫ 𝟙 (T.obj L)
  rw [Category.id_comp, Category.comp_id]
  change ForgetEnrichment.homTo SSet.{1} (T.map f) ≫
    (cochainToSSet LargeInt).map (𝟙 (dgHomComplex LargeInt (U K) (U L))) =
      ForgetEnrichment.homTo SSet.{1} (T.map f)
  rw [(cochainToSSet LargeInt).map_id]
  exact Category.comp_id (ForgetEnrichment.homTo SSet.{1} (T.map f))

end MathlibExt.AlgebraicGeometry.NativeEtaleDerivedFibreModels
