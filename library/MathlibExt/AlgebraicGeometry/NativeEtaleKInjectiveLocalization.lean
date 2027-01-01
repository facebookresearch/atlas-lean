/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeEtaleDerivedFibreModels
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import MathlibExt.AlgebraicTopology.CategoricalSource.NerveFullyFaithful
import MathlibExt.AlgebraicTopology.Quasicategory.LocalizationCriterion
import MathlibExt.AlgebraicTopology.StableInfinityFiniteDiagrams
import MathlibExt.CategoryTheory.DGSourceMore.DGNerveLocalization
import MathlibExt.CategoryTheory.NerveHomotopy

/-!
# Localization by native K-injective étale coefficient complexes

Consider a functorial K-injective resolution of the complexes of étale coefficient sheaves on a
quasi-compact and quasi-separated scheme, normalized on the whole category of coefficient complexes.
The resolution nerve is a map from the nerve of this category to the nerve of the differential
graded category of K-injective complexes. It sends quasi-isomorphisms to equivalences, and
restriction along it identifies the functor quasicategories out of its target with the full
simplicial subsets of the functors which send quasi-isomorphisms to equivalences
(`native_coefficient_kinjective_localization`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open _root_.AlgebraicGeometry HomologicalComplex CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.NativeDGNerveModels
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open MathlibExt.AlgebraicTopology.StableInfinityFiniteDiagrams
open scoped Simplicial

namespace MathlibExt.AlgebraicGeometry.NativeEtaleDerivedFibreModels

open GeneralArcCoverModels GeneralEtaleCoefficientModels NativeEtaleCoefficientSourceModels
open SimplicialDerivedModels GeneralEtaleDerivedEnhancements

variable (Λ : Type) [Ring Λ]

section limits

private theorem hasLimitsOfShape_complex_sheaf {S : Type*} [Category* S]
    (T : GrothendieckTopology S) {C : Type*} [Category* C] [Preadditive C] {J : Type*}
    [Category* J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (CochainComplex (Sheaf T C) ℤ) := inferInstance

private theorem hasProducts_coefficientComplexes (Y : Scheme.{0}) :
    HasProducts.{1} (CoefficientComplexes Λ Y) := fun J => by
  have : HasLimitsOfShape (Discrete J) (ModuleCat.{1} Λ) :=
    (ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}).has_limits_of_shape _
  exact hasLimitsOfShape_complex_sheaf _

private theorem hasEqualizers_coefficientComplexes (Y : Scheme.{0}) :
    HasEqualizers (CoefficientComplexes Λ Y) := by
  have : HasLimitsOfShape WalkingParallelPair (ModuleCat.{1} Λ) :=
    (ModuleCat.hasLimitsOfSize.{0, 0, 1, 0}).has_limits_of_shape _
  exact hasLimitsOfShape_complex_sheaf _

private theorem hasFiniteProducts_coefficientComplexes (Y : Scheme.{0}) :
    HasFiniteProducts (CoefficientComplexes Λ Y) :=
  ⟨fun n => by
    have : HasLimitsOfShape (Discrete (Fin n)) (ModuleCat.{1} Λ) :=
      (ModuleCat.hasLimitsOfSize.{0, 0, 1, 0}).has_limits_of_shape _
    exact hasLimitsOfShape_complex_sheaf _⟩

end limits

section source

variable (X : QcqsScheme) (N : CoefficientDGOrdinarySource Λ X.scheme)
  (F : CoefficientSimplicialFunctorSource Λ X.scheme N)

private theorem eq_of_heq_eHomEquiv {D : Type 2} [Category.{1} D] [SimplicialCategory D]
    {a b a' b' : D} (p : a = a') (q : b = b') (s : a ⟶ b) (t : a' ⟶ b')
    (h : HEq (eHomEquiv SSet s) (eHomEquiv SSet t)) : s = eqToHom p ≫ t ≫ eqToHom q.symm := by
  subst p q
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (eHomEquiv SSet).injective (eq_of_heq h)

private theorem functor_eq : F.functor =
    letI := N.ordinary
    underlyingToDGSimplicial LargeInt (CoefficientComplexes Λ X.scheme) := by
  let := N.ordinary
  have ho (K : CoefficientComplexes Λ X.scheme) :
      sourceObject Λ X.scheme N K = dgSimplicialObj LargeInt K :=
    congrArg (ForgetEnrichment.of SSet.{1})
      (DGSimplicialCategory.of_underlying LargeInt (op (op K)))
  refine CategoryTheory.Functor.ext (fun K => (F.objects K).trans (ho K)) fun K L f => ?_
  have h₁ : F.functor.map f =
      eqToHom (F.objects K) ≫ sourceMorphism Λ X.scheme N f ≫ eqToHom (F.objects L).symm := by
    rw [← F.maps f]; simp
  have h₂ := eq_of_heq_eHomEquiv (ho K) (ho L) (sourceMorphism Λ X.scheme N f)
    (dgSimplicialHom LargeInt f) (by unfold sourceMorphism; exact cast_heq _ _)
  rw [h₁, h₂]
  simp
  rfl

/- The simplicial nerve of the simplicial category of all coefficient complexes. -/
private abbrev sourceNerve : SSet.{2} := SimplicialNerve (sourceSimplicialCategory Λ X.scheme N)

/- The map from the nerve of the category of coefficient complexes to the simplicial nerve of the
simplicial category of coefficient complexes. -/
private abbrev comparison : nerve (CoefficientComplexes Λ X.scheme) ⟶ sourceNerve Λ X N :=
  nerveMap F.functor ≫ SimplicialNerve.fromNerve _

/- The edges of the nerve of the category of coefficient complexes given by homotopy equivalences.
-/
private def IsHomotopyEdge (e : (nerve (CoefficientComplexes Λ X.scheme)) _⦋1⦌) : Prop :=
  ∃ (K L : CoefficientComplexes Λ X.scheme) (f : K ⟶ L),
    homotopyEquivalences (CoefficientSheaves Λ X.scheme) (.up ℤ) f ∧ e = ComposableArrows.mk₁ f

private theorem isCochainEnrichment :
    letI := N.ordinary
    IsCochainEnrichment LargeInt (CoefficientSheaves Λ X.scheme) :=
  letI := coefficientLinear Λ X.scheme
  isCochainEnrichment_of_eq N.ordinary N.enrichment_normalization N.unit_zero N.unit_normalization

private theorem comparison_eq : comparison Λ X N F =
    letI := N.ordinary
    nerveMap (underlyingToDGSimplicial LargeInt (CoefficientComplexes Λ X.scheme)) ≫
      SimplicialNerve.fromNerve _ :=
  congrArg (fun G => nerveMap G ≫
    SimplicialNerve.fromNerve (sourceSimplicialCategory Λ X.scheme N)) (functor_eq Λ X N F)

private theorem comparison_extends
    [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)] :
    SSet.ExtendsInverting (comparison Λ X N F) (IsHomotopyEdge Λ X) := by
  let := N.ordinary
  intro U V p _ _ f g hfg hf
  rw [comparison_eq] at hfg ⊢
  have := hasProducts_coefficientComplexes Λ X.scheme
  have := hasEqualizers_coefficientComplexes Λ X.scheme
  have := hasFiniteProducts_coefficientComplexes Λ X.scheme
  exact exists_lift_dgNerve (isCochainEnrichment Λ X N) f g hfg fun i hi => hf _ ⟨_, _, i, hi, rfl⟩

private theorem functor_obj (K : CoefficientComplexes Λ X.scheme) :
    letI := N.ordinary
    F.functor.obj K = dgSimplicialObj LargeInt K := by
  rw [functor_eq]
  rfl

private theorem comparison_surjective :
    Function.Surjective ((comparison Λ X N F).app (op ⦋0⦌)) := by
  let := N.ordinary
  intro x
  obtain ⟨y, rfl⟩ :=
    (SimplicialNerve.vertexEquiv (sourceSimplicialCategory Λ X.scheme N)).symm.surjective x
  let K : CoefficientComplexes Λ X.scheme := (ForgetEnrichment.to SSet.{1} y).unop.unop
  refine ⟨nerveEquiv.symm K, ?_⟩
  rw [SimplicialNerve.vertexEquiv_symm_apply]
  refine congrArg ((SimplicialNerve.fromNerve _).app (op ⦋0⦌)) (nerveEquiv.injective ?_)
  exact functor_obj Λ X N F K

private theorem comparison_inverts (e : (nerve (CoefficientComplexes Λ X.scheme)) _⦋1⦌)
    (he : IsHomotopyEdge Λ X e) :
    IsEquivalenceEdge (sourceNerve Λ X N) ((comparison Λ X N F).app _ e) := by
  obtain ⟨K, L, f, hf, rfl⟩ := he
  rw [comparison_eq]
  let := N.ordinary
  exact isEquivalenceEdge_of_homotopyEquivalences (isCochainEnrichment Λ X N) f hf

private theorem sourceNerve_quasicategory : SSet.Quasicategory (sourceNerve Λ X N) := by
  let := N.ordinary
  let : DGCategory LargeInt (CoefficientComplexes Λ X.scheme) := N.ordinary.toEnrichedCategory
  exact dgNerve_quasicategory LargeInt (CoefficientComplexes Λ X.scheme)

end source

section resolution

variable [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
  (X : QcqsScheme) (N : CoefficientDGOrdinarySource Λ X.scheme)
  (F : CoefficientSimplicialFunctorSource Λ X.scheme N)
  (R : KInjectiveResolutionSource Λ X N F)

/- The edges of the nerve of the category of coefficient complexes given by quasi-isomorphisms. -/
private def IsQuasiEdge (e : (nerve (CoefficientComplexes Λ X.scheme)) _⦋1⦌) : Prop :=
  ∃ (K L : CoefficientComplexes Λ X.scheme) (f : K ⟶ L), QuasiIso f ∧ e = ComposableArrows.mk₁ f

/- The inclusion of the simplicial category of K-injective complexes, as a simplicial functor. -/
private def inclusionFunctor : EnrichedFunctor SSet.{1} (kinjectiveSimplicialCategory Λ X N)
    (sourceSimplicialCategory Λ X.scheme N) :=
  letI := N.ordinary
  letI : DGCategory LargeInt (CoefficientComplexes Λ X.scheme) := N.ordinary.toEnrichedCategory
  dgSimplicialFunctor (DGFullSubcategory.inclusion (R := LargeInt)
    (P := IsKInjective (Λ := Λ) (X := X.scheme)))

private instance isIso_inclusionFunctor_map (x y : kinjectiveSimplicialCategory Λ X N) :
    IsIso ((inclusionFunctor Λ X N).map x y) := by
  let := N.ordinary
  let : DGCategory LargeInt (CoefficientComplexes Λ X.scheme) := N.ordinary.toEnrichedCategory
  change IsIso ((cochainToSSet LargeInt).map
    ((DGFullSubcategory.inclusion (R := LargeInt) (P := IsKInjective (Λ := Λ) (X := X.scheme))).map
      ((ForgetEnrichment.to SSet.{1} x).underlying LargeInt)
      ((ForgetEnrichment.to SSet.{1} y).underlying LargeInt)))
  rw [DGFullSubcategory.inclusion_map]
  infer_instance

private theorem inclusionFunctor_obj (x : kinjectiveSimplicialCategory Λ X N) :
    letI := N.ordinary
    letI : DGCategory LargeInt (CoefficientComplexes Λ X.scheme) := N.ordinary.toEnrichedCategory
    (ForgetEnrichment.to SSet.{1} ((inclusionFunctor Λ X N).obj x)).unop.unop =
      (ForgetEnrichment.to SSet.{1} x).unop.unop.obj :=
  letI := N.ordinary
  letI : DGCategory LargeInt (CoefficientComplexes Λ X.scheme) := N.ordinary.toEnrichedCategory
  DGFullSubcategory.inclusion_obj (R := LargeInt) _

private theorem inclusionFunctor_injective : Function.Injective (inclusionFunctor Λ X N).obj := by
  let := N.ordinary
  let : DGCategory LargeInt (CoefficientComplexes Λ X.scheme) := N.ordinary.toEnrichedCategory
  intro x y h
  have h' : (ForgetEnrichment.to SSet.{1} x).unop.unop.obj =
      (ForgetEnrichment.to SSet.{1} y).unop.unop.obj := by
    rw [← inclusionFunctor_obj, ← inclusionFunctor_obj, h]
  exact congrArg (fun K : DGFullSubcategory (IsKInjective (Λ := Λ) (X := X.scheme)) =>
    (ForgetEnrichment.of SSet.{1} (op (op K)) : kinjectiveSimplicialCategory Λ X N))
      (DGFullSubcategory.ext h')

/- The map from the nerve of the differential graded category of K-injective complexes to the nerve
of the differential graded category of all coefficient complexes. -/
private def inclusionNerve : kinjectiveNerve Λ X N ⟶ sourceNerve Λ X N :=
  simplicialNerveMap (inclusionFunctor Λ X N)

private instance mono_inclusionNerve : Mono (inclusionNerve Λ X N) :=
  mono_simplicialNerveMap _ (inclusionFunctor_injective Λ X N)

private theorem resolutionNerve_comp_inclusionNerve :
    resolutionNerve Λ X N F R ≫ inclusionNerve Λ X N =
      nerveMap R.replacement ≫ comparison Λ X N F := by
  have h := fromNerve_comp_simplicialNerveMap (inclusionFunctor Λ X N) (kinjectiveInclusion Λ X N)
    (fun _ => rfl) (fun f => by rw [eqToHom_refl, Category.comp_id]; rfl)
  change (nerveMap R.native ≫ SimplicialNerve.fromNerve _) ≫
    simplicialNerveMap (inclusionFunctor Λ X N) = _
  rw [Category.assoc, h, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun G => nerveMap G ≫ SimplicialNerve.fromNerve _) R.whole_normalization

/- The homotopy from the identity to the replacement functor given by the augmentation, on the
nerve of the category of coefficient complexes. -/
private def augmentationHomotopy : nerve (CoefficientComplexes Λ X.scheme) ⊗ Δ[1] ⟶
    nerve (CoefficientComplexes Λ X.scheme) := NatTrans.nerveHomotopyMap R.augmentation

private theorem ι₀_augmentationHomotopy : SSet.ι₀ ≫ augmentationHomotopy Λ X N F R = 𝟙 _ :=
  (NatTrans.nerveHomotopy R.augmentation).h₀.trans (nerveMap_id)

private theorem ι₁_augmentationHomotopy :
    SSet.ι₁ ≫ augmentationHomotopy Λ X N F R = nerveMap R.replacement :=
  (NatTrans.nerveHomotopy R.augmentation).h₁

private theorem augmentationHomotopy_edge (a : (nerve (CoefficientComplexes Λ X.scheme)) _⦋0⦌) :
    (augmentationHomotopy Λ X N F R).app _ (((nerve _).σ 0 a, SSet.edgeId) :
      (nerve (CoefficientComplexes Λ X.scheme) ⊗ Δ[1] : SSet.{2}) _⦋1⦌) =
        ComposableArrows.mk₁ (R.augmentation.app (nerveEquiv a)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (NatTrans.nerveCylinderFunctor_map_zero_one R.augmentation
    (((nerve (CoefficientComplexes Λ X.scheme)).σ 0 a).map' 0 1)).trans ?_
  have h : ((nerve (CoefficientComplexes Λ X.scheme)).σ 0 a).map' 0 1 = 𝟙 _ := a.map_id _
  rw [h, R.replacement.map_id, Category.comp_id]
  rfl

private theorem isKInjective_of {K : CoefficientComplexes Λ X.scheme}
    (hK : IsKInjective (Λ := Λ) K) : CochainComplex.IsKInjective K := by
  constructor
  intro A f hA
  have hzero := fun n => (A.exactAt_iff_isZero_homology n).mp (hA n)
  obtain ⟨b, hb⟩ := hK A hzero 0 (Cochain.ofHom f) (δ_ofHom f)
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨b, ?_⟩⟩
  rw [Cochain.ofHom_zero, add_zero]
  exact hb.symm

private theorem augmentation_homotopyEquivalence {K : CoefficientComplexes Λ X.scheme}
    (hK : IsKInjective (Λ := Λ) K) :
    homotopyEquivalences (CoefficientSheaves Λ X.scheme) (.up ℤ) (R.augmentation.app K) := by
  have : CochainComplex.IsKInjective ((𝟭 (CoefficientComplexes Λ X.scheme)).obj K) :=
    isKInjective_of Λ X hK
  have := isKInjective_of Λ X (R.kinjective K)
  exact (CochainComplex.IsKInjective.quasiIso_iff _).mp (R.quasi K)

private theorem replacement_homotopyEquivalence {K L : CoefficientComplexes Λ X.scheme}
    (f : K ⟶ L) (hf : QuasiIso f) :
    homotopyEquivalences (CoefficientSheaves Λ X.scheme) (.up ℤ) (R.replacement.map f) := by
  have := isKInjective_of Λ X (R.kinjective K)
  have := isKInjective_of Λ X (R.kinjective L)
  have := R.quasi K
  have := R.quasi L
  rw [← CochainComplex.IsKInjective.quasiIso_iff,
    ← quasiIso_iff_comp_left (R.augmentation.app K),
    ← R.augmentation.naturality f, Functor.id_map]
  infer_instance

private theorem kinjectiveNerve_quasicategory : SSet.Quasicategory (kinjectiveNerve Λ X N) := by
  let := N.ordinary
  let : DGCategory LargeInt (CoefficientComplexes Λ X.scheme) := N.ordinary.toEnrichedCategory
  exact dgNerve_quasicategory LargeInt (DGFullSubcategory (IsKInjective (Λ := Λ) (X := X.scheme)))

private theorem isKInjective_of_mem_range (a : (nerve (CoefficientComplexes Λ X.scheme)) _⦋0⦌)
    (ha : (comparison Λ X N F).app _ a ∈ Set.range ((inclusionNerve Λ X N).app (op ⦋0⦌))) :
    IsKInjective (Λ := Λ) (nerveEquiv a) := by
  let := N.ordinary
  let : DGCategory LargeInt (CoefficientComplexes Λ X.scheme) := N.ordinary.toEnrichedCategory
  obtain ⟨y, hy⟩ := ha
  let x : kinjectiveSimplicialCategory Λ X N :=
    EnrichedFunctor.obj (C := SimplicialThickening (ULift.{1} (Fin 1))) (V := SSet.{1}) y ⟨⟨0⟩⟩
  have h₁ : (inclusionFunctor Λ X N).obj x = F.functor.obj (nerveEquiv a) := by
    have h := congrArg (SimplicialNerve.vertexEquiv (sourceSimplicialCategory Λ X.scheme N)) hy
    have h₀ : (comparison Λ X N F).app (op ⦋0⦌) a =
        (SimplicialNerve.fromNerve _).app (op ⦋0⦌) ((nerveMap F.functor).app (op ⦋0⦌) a) := rfl
    have h₀' : (inclusionNerve Λ X N).app (op ⦋0⦌) y =
        EnrichedFunctor.comp (C := SimplicialThickening (ULift.{1} (Fin 1))) SSet.{1} y
          (inclusionFunctor Λ X N) :=
      simplicialNerveMap_app (inclusionFunctor Λ X N) (op ⦋0⦌) y
    rw [h₀', h₀, SimplicialNerve.fromNerve_app_apply,
      SimplicialNerve.vertexEquiv_apply, SimplicialNerve.vertexEquiv_apply] at h
    exact h
  have h₂ : (ForgetEnrichment.to SSet.{1} x).unop.unop.obj = nerveEquiv a := by
    rw [← inclusionFunctor_obj, h₁, functor_obj]
    rfl
  rw [← h₂]
  exact (ForgetEnrichment.to SSet.{1} x).unop.unop.property

private theorem resolutionNerve_inverts (K L : CoefficientComplexes Λ X.scheme)
    (f : K ⟶ L) (hf : QuasiIso f) :
    IsEquivalenceEdge (kinjectiveNerve Λ X N)
      ((resolutionNerve Λ X N F R).app (op ⦋1⦌) (nerve.edgeMk f).edge) := by
  refine SSet.isEquivalenceEdge_of_full (inclusionNerve Λ X N)
    (fullEnhancedSubcategory_le_range_simplicialNerveMap (inclusionFunctor Λ X N)) _ ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (resolutionNerve_comp_inclusionNerve Λ X N F R) (op ⦋1⦌)) (nerve.edgeMk f).edge
  refine (congrArg (IsEquivalenceEdge _) h).mpr (comparison_inverts Λ X N F _ ⟨_, _,
    R.replacement.map f, replacement_homotopyEquivalence Λ X N F R f hf, ?_⟩)
  exact nerveMap_app_mk₁ _ _

private theorem restriction_range (C : SSet.{2}) :
    SSet.Subcomplex.range (precomposition (resolutionNerve Λ X N F R) C) ≤
      (mapping (nerve (CoefficientComplexes Λ X.scheme)) C).fullEnhancedSubcategory
        (InvertsCoefficientQuasi Λ X C) := by
  rw [SSet.range_le_fullEnhancedSubcategory_iff]
  intro a
  obtain ⟨g, rfl⟩ := (mappingZero _ _).surjective a
  rw [mappingZero_precomposition]
  intro K L f hf
  rw [Equiv.symm_apply_apply]
  exact IsEquivalenceEdge.map g (resolutionNerve_inverts Λ X N F R K L f hf)

private theorem restriction_weak (C : SSet.{2}) [SSet.Quasicategory C] :
    CategoricalWeakEquivalence (SSet.Subcomplex.lift
      (precomposition (resolutionNerve Λ X N F R) C) (restriction_range Λ X N F R C)) := by
  have := sourceNerve_quasicategory Λ X N
  have := kinjectiveNerve_quasicategory Λ X N
  refine SSet.categoricalWeakEquivalence_restriction (i := inclusionNerve Λ X N)
    (W := IsQuasiEdge Λ X) (comparison_extends Λ X N F) (comparison_surjective Λ X N F)
    (comparison_inverts Λ X N F) ?_
    (fullEnhancedSubcategory_le_range_simplicialNerveMap (inclusionFunctor Λ X N))
    (resolutionNerve_comp_inclusionNerve Λ X N F R) ?_ (augmentationHomotopy Λ X N F R)
    (ι₀_augmentationHomotopy Λ X N F R) (ι₁_augmentationHomotopy Λ X N F R) ?_ ?_ C _ ?_ _
  · rintro _ ⟨K, L, f, hf, rfl⟩
    exact ⟨K, L, f, homotopyEquivalences_le_quasiIso _ _ _ hf, rfl⟩
  · rintro _ ⟨K, L, f, hf, rfl⟩
    exact resolutionNerve_inverts Λ X N F R K L f hf
  · intro a
    exact ⟨_, _, _, R.quasi _, augmentationHomotopy_edge Λ X N F R a⟩
  · intro a ha
    exact ⟨_, _, _, augmentation_homotopyEquivalence Λ X N F R
      (isKInjective_of_mem_range Λ X N F a ha), augmentationHomotopy_edge Λ X N F R a⟩
  · intro a
    constructor
    · rintro h _ ⟨K, L, f, hf, rfl⟩
      exact h K L f hf
    · intro h K L f hf
      exact h _ ⟨K, L, f, hf, rfl⟩

end resolution

variable [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
  (X : QcqsScheme) (N : CoefficientDGOrdinarySource Λ X.scheme)
  (F : CoefficientSimplicialFunctorSource Λ X.scheme N)

/--
The full native K-injective DG model realizes the whole ordinary quasi-isomorphism localization.
-/
public theorem native_coefficient_kinjective_localization (R : KInjectiveResolutionSource Λ X N F) :
  KInjectiveLocalizationSource Λ X N F R where
  invert := resolutionNerve_inverts Λ X N F R
  universal C _ := ⟨_, rfl, restriction_weak Λ X N F R C⟩

end MathlibExt.AlgebraicGeometry.NativeEtaleDerivedFibreModels
