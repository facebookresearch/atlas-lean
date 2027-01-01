/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
import MathlibExt.AlgebraicGeometry.GeometricTestEnvelope
import MathlibExt.CategoryTheory.EnrichedDGModuleRestriction
import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# Geometric Yoneda modules on the full envelope

Normalize the constant coefficient algebra by its Moore inclusion, then extend the
given diagram of pulled back tests to the entire lifted tensor category. Restricting
the enriched Yoneda embedding along this extension gives literal geometric Hom
complexes. Precomposition gives both actions and the Yoneda map on the target
variable gives signed postcomposition in every degree.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open scoped Simplicial

universe u

open _root_.CategoryTheory.Limits _root_.AlgebraicTopology
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients
open MathlibExt.AlgebraicGeometry.GeometricTestEnvelope
open CochainComplex.HomComplex

section Coefficient

variable {k : Type u} [CommRing k] (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{u} k)

private def normalizeConst : OrdinaryCoefficientSource N A := by
  let M := ordinaryAlgebras.obj A
  let X := M ⋙ toModules k
  let ev (i : ℤ) := (HomologicalComplex.eval (ModuleCat k) (.up ℤ) i).mapIso (N.model M).complexIso
  let e := asIso (⊤ : Subobject (X.obj (op ⦋0⦌))).arrow
  refine ⟨(ev 0 ≪≫ normalizedDegreeIso M 0 ≪≫ e).toLinearEquiv, fun _ ↦ rfl, ?_⟩
  intro i hi
  apply IsZero.of_iso _ (ev i)
  cases i with
  | ofNat n =>
    apply (normalizedChain M).isZero_extend_X (ComplexShape.embeddingUpIntLE 0)
    intro m
    simp only [ComplexShape.embeddingUpIntLE_f]
    change 0 - (m : ℤ) ≠ (n : ℤ)
    change (n : ℤ) ≠ 0 at hi
    omega
  | negSucc n =>
    apply IsZero.of_iso _ (normalizedDegreeIso M (n + 1))
    let ι := (NormalizedMooreComplex.objX X (n + 1)).arrow
    have h := DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := X) n
      (0 : Fin (n + 1)) (by simp)
    have hid : SimplicialObject.δ X (0 : Fin (n + 1)).succ = 𝟙 _ := (toModules k).map_id _
    rw [hid] at h
    exact IsZero.of_mono_eq_zero ι ((Category.comp_id ι).symm.trans h)

end Coefficient

section Yoneda

variable {k : Type u} [CommRing k] {C D : DGCat k} (F : C ⟶ D) (P : D → Prop)

private def yonedaAlong :
    EnrichedFunctor (Cochains k) (DGFullSubcategory P) (RightModule k C) :=
  let G := (dgYoneda k).comp _ (enriched_dg_module_restriction k C D F).functor
  { obj := fun E ↦ G.obj E.obj
    map := fun E E' ↦ G.map E.obj E'.obj
    map_id := fun E ↦ G.map_id E.obj
    map_comp := fun E E' E'' ↦ G.map_comp E.obj E'.obj E''.obj }

/-- Apply `EnrichedFunctor.comp_dgMap` and `EnrichedFunctor.op_dgMap` to a representable
restricted along F, with endpoints in the opposite category. -/
private lemma yonedaAlong_map (E : DGFullSubcategory P) {x y : Cᵒᵖ} {n : ℤ} (a : DGHom k n x y) :
    ((yonedaAlong F P).obj E).toEnrichedFunctor.dgMap n a =
      (dgRepresentable k E.obj).dgMap n (X := op (F.obj x.unop)) (Y := op (F.obj y.unop))
        (F.dgMap n (X := y.unop) (Y := x.unop) a) := by
  change ((EnrichedFunctor.op (V := Cochains k) F).comp _ (dgRepresentable k E.obj)).dgMap n a = _
  rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.op_dgMap]
  rfl

/-- Apply `RestrictionModel.component_eq` to the signed Yoneda component given by
`dgApp_dgPostcompHom` on the ambient objects of the full subcategory. -/
private lemma yonedaAlong_app (E E' : DGFullSubcategory P) (n : ℤ) (a : DGHom k n E E') (x : Cᵒᵖ) :
    HEq (DGFunctor.dgApp k n x ((yonedaAlong F P).dgMap n a))
      (dgPostcomp k (op (F.obj x.unop)) n (X := E.obj) (X' := E'.obj) a) := by
  have h : (yonedaAlong F P).dgMap n a =
      ((dgYoneda k).comp _ (enriched_dg_module_restriction k C D F).functor).dgMap n
        (X := E.obj) (Y := E'.obj) a := by
    rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply]
    rfl
  rw [h, EnrichedFunctor.comp_dgMap]
  refine (RestrictionModel.component_eq (enriched_dg_module_restriction k C D F)
    ((dgYoneda k).obj E.obj) ((dgYoneda k).obj E'.obj) n ((dgYoneda k).dgMap n
      (X := E.obj) (Y := E'.obj) a) x).trans ?_
  rw [dgYoneda_dgMap]
  exact heq_of_eq (dgApp_dgPostcompHom k (X := E.obj) (X' := E'.obj) a (op (F.obj x.unop)))

end Yoneda

section Scalars

variable {k A : CommRingCat.{u}} {X : SourceSpace.{u}} [SiteSource X]
  (π : X.sheaf ⟶ represented.obj (Spec A)) {ρ : X.sheaf ⟶ represented.obj (Spec k)}
  (S : ScalarLinearitySource k ρ)

private lemma precomp_section (M E : geometricDG S) (a : A) (i : ℤ)
    (x : DGHom (LargeScalar k) i M E) (j j' : ℤ) (h : j + i = j') (U : EtaleChart X)
    (s : (M.X j).val.obj (op U)) :
    let az := cochainEval (LargeScalar k) x 0 i (add_zero i)
      ((dgRepresentable (LargeScalar k) E).dgMap 0 (X := op M) (Y := op M)
        (chartAction π S M a))
    (((az : Cochain M E i).v j j' h).val.app (op U)).hom s =
      chartScalarMap A π U a • (((x : Cochain M E i).v j j' h).val.app (op U)).hom s := by
  let := S.linear
  dsimp only
  rw [dgRepresentable_dgMap, cochainEval_apply]
  have e := dgPrecomp_v (LargeScalar k) E (chartAction π S M a) i i (add_zero i) x
  refine (congrArg (fun z : Cochain M E i ↦ ((z.v j j' h).val.app (op U)).hom s) e).trans ?_
  change (((dgComp (LargeScalar k) (C := CochainComplex (Modules X) ℤ)
    (X := M) (Y := M) (Z := E) (chartAction π S M a) x (zero_add i) :
      Cochain M E i).v j j' h).val.app (op U)).hom s = _
  rw [dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul,
    Cochain.zero_cochain_comp_v]
  let f := ((x : Cochain M E i).v j j' h).val.app (op U)
  exact (congrArg f.hom (chartAction_apply π S M a j U s)).trans (f.hom.map_smul _ s)

end Scalars

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (C : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
  (SB : ScalarLinearitySource B.ring (affineProperProjection D B))
  (UL : CochainLiftModel B.ring)
  (T : SmallPerfectTestModel O L J C SB UL)
  (F : DGFrame B.ring (oppositeCategory T.category))

variable {N : ShuffleAlgebraFunctor B.ring} {S : AffineScalarSystem N}
  (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} B.ring)
  (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)
  (SA : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
  (R : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
    (affineProperProjection D B) (baseCoefficientProjection D B A) SB SA)

variable (V : TestPullbackDGSource R (frameTestCategory UL F) FB.functor)

section Generators

variable (K : OrdinaryCoefficientSource N A)

local notation "G" => extend (C := oppositeCategory (F.diagram.obj ⦋0⦌))
  (coefficientProjection D B A) SA UL K V.target

private lemma test_image (r r' : F.diagram.obj ⦋0⦌) (n : ℤ) (a : DGHom B.ring n r r') :
    (G).dgMap n (X := (envelopeTest UL F N A r').unop) (Y := (envelopeTest UL F N A r).unop)
      (testGenerator UL F N A a) =
      V.target.dgMap n (X := ULift.up (op r')) (Y := ULift.up (op r)) (ULift.up a) := by
  let u : coefficientCategory N (ordinaryAlgebras.obj A) := PUnit.unit
  have e := extend_pure (C := oppositeCategory (F.diagram.obj ⦋0⦌))
    (coefficientProjection D B A) SA UL K V.target (op r', u) (op r, u)
    (n := n) a (dgId B.ring u)
  rw [degreeZero_id, chartAction_one, dgComp_dgId, dgTensorHom_def] at e
  unfold testGenerator
  rw [dgId_op]
  exact e

private lemma scalar_image (r : F.diagram.obj ⦋0⦌) (a : A) :
    (G).dgMap 0 (X := (envelopeTest UL F N A r).unop) (Y := (envelopeTest UL F N A r).unop)
      (scalarTestGenerator UL F N A K r a) =
      chartAction (coefficientProjection D B A) SA (V.target.obj (ULift.up (op r))) a := by
  let u : coefficientCategory N (ordinaryAlgebras.obj A) := PUnit.unit
  have e := extend_pure (C := oppositeCategory (F.diagram.obj ⦋0⦌))
    (coefficientProjection D B A) SA UL K V.target (op r, u) (op r, u)
    (n := 0) (dgId B.ring (C := (F.diagram.obj ⦋0⦌)ᵒᵖ) (op r)) (K.degreeZero.symm a)
  rw [LinearEquiv.apply_symm_apply, ← lift_dgId UL, V.target.dgMap_dgId, dgId_dgComp,
    dgTensorHom_def, dgId_op] at e
  exact e

end Generators

/-- Construct the geometric enveloping module with literal test Hom values, coefficient actions and all target Hom maps. -/
public def native_geometric_enveloping_yoneda :
  GeometricEnvelopingYoneda O L J C D B SB UL T F (N := N) A Q FB SA R V := by
  let K := normalizeConst N A
  let H := extend (C := oppositeCategory (F.diagram.obj ⦋0⦌))
    (coefficientProjection D B A) SA UL K V.target
  let W := qcohProperty O L J C SA
  refine ⟨K, yonedaAlong H W, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro E r r' n a
    apply heq_of_eq
    rw [yonedaAlong_map]
    exact congrArg ((dgRepresentable (LargeScalar B.ring) E.obj).dgMap n
      (X := op (V.target.obj (ULift.up (op r)))) (Y := op (V.target.obj (ULift.up (op r')))))
      (test_image O L J C D B SB UL T F A Q FB SA R V K r r' n a)
  · intro E r a i x
    dsimp only
    intro j j' h U s
    have e := yonedaAlong_map H W E (scalarTestGenerator UL F N A K r a)
    have hs := scalar_image O L J C D B SB UL T F A Q FB SA R V K r a
    rw [hs] at e
    rw [e]
    exact precomp_section (coefficientProjection D B A) SA
      (V.target.obj (ULift.up (op r))) E.obj a i x j j' h U s
  · intro E E' n a r
    exact yonedaAlong_app H W E E' n a (envelopeTest UL F N A r)

end WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted
