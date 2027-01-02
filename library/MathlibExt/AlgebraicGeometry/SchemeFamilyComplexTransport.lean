/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperComplexFamilySources
import MathlibExt.AlgebraicGeometry.ClassicalEtalePushforwardCoherence
import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalEtaleCompositeDerivation
import MathlibExt.AlgebraicGeometry.SpaceFamilyChartComparison
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Pullback of relative perfect complexes in a scheme family

Fix a proper, flat, finitely presented morphism of schemes, small étale structure
sheaves on all schemes, a pullback system and affine module sources over all
commutative rings. For any map of tests over the base, derived pullback preserves
relative perfection together with vanishing of negative self-Ext on every field fibre.
At each new point the tensor comparison supplies an affine chart, a relative perfect
complex and an isomorphism with the restricted object. Composition of derived pullbacks
transports the field condition.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence (etaleDerivedComp)

universe u

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.SchemeFamilyTransport

variable {D : ProperComplexesSituation.{u}} {T T' : FamilyTest D} (h : T ⟶ T')

private lemma familySquare :
    IsPullback (familyProjection D T) (familyMap h) h.left (familyProjection D T') := by
  apply IsPullback.flip
  refine IsPullback.of_right ?_ (familyMap_projection h) (IsPullback.of_hasPullback D.f T'.hom)
  simpa [familyMap, familyProjection] using IsPullback.of_hasPullback D.f T.hom

private lemma baseChart (C : RelativeAffineChart T') (x : familySpace D T)
    (hx : familyMap h x ∈ Set.range C.sourceOpen) :
    ∃ (A : CommRingCat.{u}) (j : Spec A ⟶ T.left) (γ : C.A ⟶ A),
      IsOpenImmersion j ∧ familyProjection D T x ∈ Set.range j ∧
        Spec.map γ ≫ C.baseOpen = j ≫ h.left := by
  have := C.base_openImmersion
  have hm : familyProjection D T x ∈ h.left ⁻¹ᵁ C.baseOpen.opensRange := by
    obtain ⟨y, hy⟩ := hx
    refine ⟨Spec.map C.coefficient y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← C.square, Scheme.Hom.comp_apply, hy,
      ← Scheme.Hom.comp_apply, familyMap_projection, Scheme.Hom.comp_apply]
  obtain ⟨A, j, hj, hxj, hs⟩ := Scheme.exists_affine_mem_range_and_range_subset hm
  have inc : Set.range (j ≫ h.left) ⊆ Set.range C.baseOpen := by
    rintro _ ⟨y, rfl⟩
    exact hs ⟨y, rfl⟩
  obtain ⟨γ, hγ⟩ := Scheme.Spec.map_surjective (X := op A) (Y := op C.A)
    (IsOpenImmersion.lift C.baseOpen (j ≫ h.left) inc)
  refine ⟨A, j, γ.unop, hj, hxj, ?_⟩
  change Scheme.Spec.map γ ≫ C.baseOpen = _
  rw [hγ, IsOpenImmersion.lift_fac]

private lemma chart (C : RelativeAffineChart T') (x : familySpace D T)
    (hx : familyMap h x ∈ Set.range C.sourceOpen) :
    ∃ (U : RelativeAffineChart T) (γ : C.A ⟶ U.A) (δ : C.B ⟶ U.B),
      IsPushout γ C.coefficient U.coefficient δ ∧ x ∈ Set.range U.sourceOpen ∧
        U.sourceOpen ≫ familyMap h = Spec.map δ ≫ C.sourceOpen := by
  obtain ⟨A, j, γ, hj, hxj, hγ⟩ := baseChart h C x hx
  have := C.base_openImmersion
  have := C.source_openImmersion
  let p := isPullback_SpecMap_pushout γ C.coefficient
  let q := familySquare h
  let a := pullback.map _ _ _ _ j C.sourceOpen C.baseOpen hγ C.square.symm
  let i := p.isoPullback.hom ≫ a ≫ q.isoPullback.inv
  have flat : Flat (Spec.map C.coefficient) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr C.coefficient_flat
  have hf : Flat (Spec.map (pushout.inl γ C.coefficient)) :=
    MorphismProperty.of_isPullback (P := @Flat) p.flip flat
  let U : RelativeAffineChart T :=
    ⟨A, pushout γ C.coefficient, pushout.inl γ C.coefficient, j, i, hj,
      by dsimp [i, a]; infer_instance, by simp [i, a],
      (HasRingHomProperty.Spec_iff (P := @Flat)).mp hf⟩
  refine ⟨U, γ, pushout.inr γ C.coefficient, IsPushout.of_hasPushout _ _, ?_, ?_⟩
  · have hx' : q.isoPullback.hom x ∈ Set.range a := by
      rw [show Set.range a = _ from Scheme.Pullback.range_map _ _ _ _ _ _ _ hγ C.square.symm]
      change pullback.fst h.left (familyProjection D T') (q.isoPullback.hom x) ∈ Set.range j ∧
        pullback.snd h.left (familyProjection D T') (q.isoPullback.hom x) ∈ Set.range C.sourceOpen
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        q.isoPullback_hom_fst, q.isoPullback_hom_snd]
      exact ⟨hxj, hx⟩
    obtain ⟨y, hy⟩ := hx'
    refine ⟨p.isoPullback.inv y, ?_⟩
    change i _ = _
    rw [← Scheme.Hom.comp_apply, show p.isoPullback.inv ≫ i = a ≫ q.isoPullback.inv from
      by simp [i], Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, q.isoPullback.hom_inv_id]
    rfl
  · simp [U, i, a]

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (E : EtaleDerived O (familySpace D T'))

private def pullbackComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :=
  etaleDerivedComp (classical_etale_composite_derivation O L
    (classical_etale_pushforward_coherence O L) X Y Z f g)

private lemma relative (H : IsRelativelyPerfect L J D T' E) :
    IsRelativelyPerfect L J D T ((etaleDerivedPullback (L.derived (familyMap h))).obj E) := by
  intro x
  obtain ⟨C, hx, K, ⟨e⟩⟩ := H (familyMap h x)
  obtain ⟨U, γ, δ, p, hx', w⟩ := chart h C x hx
  have hf : SpaceFamily.FlatRefinement C.coefficient U.coefficient δ :=
    ⟨γ, U.B, δ, U.coefficient, 𝟙 U.B, p.flip, RingHom.Flat.of_bijective Function.bijective_id,
      Category.comp_id _, Category.comp_id _⟩
  obtain ⟨K', ⟨e'⟩⟩ := SpaceFamily.derived_affine L J C.coefficient_flat hf K
  have a := (pullbackComp L U.sourceOpen (familyMap h)).symm.app E
  have b := (pullbackComp L (Spec.map δ) C.sourceOpen).app E
  rw [w] at a
  exact ⟨U, hx', K', ⟨a ≪≫ b ≪≫ (etaleDerivedPullback (L.derived (Spec.map δ))).mapIso e ≪≫
    e'⟩⟩

private lemma fibres (H : HasNoNegativeFibreExt L D T' E) :
    HasNoNegativeFibreExt L D T ((etaleDerivedPullback (L.derived (familyMap h))).obj E) := by
  have test : ∀ (K : Type u) [Field K] (p : Spec (CommRingCat.of K) ⟶ D.Y)
      (a : (Over.mk p : FamilyTest D) ⟶ T') (i : ℤ), i < 0 →
      let F := (etaleDerivedPullback (L.derived (familyMap a))).obj E
      Subsingleton (F ⟶ F⟦i⟧) := by
    intro K inst p a i hi
    obtain ⟨y, ⟨⟩, w⟩ := a
    change Spec (CommRingCat.of K) ⟶ T'.left at y
    change y ≫ T'.hom = p at w
    subst p
    exact H K y i hi
  intro K inst y i hi
  let g : (Over.mk (y ≫ T.hom) : FamilyTest D) ⟶ T := Over.homMk y
  have e := (pullbackComp L (familyMap g) (familyMap h)).symm.app E
  have hw : familyMap g ≫ familyMap h = familyMap (g ≫ h) := by
    apply pullback.hom_ext <;> simp [familyMap]
  rw [hw] at e
  have := test K _ (g ≫ h) i hi
  exact (e.homCongr ((shiftFunctor _ i).mapIso e)).injective.subsingleton

end MathlibExt.AlgebraicGeometry.SchemeFamilyTransport

open MathlibExt.AlgebraicGeometry.SchemeFamilyTransport

-- Keep the fully qualified family test binder exactly as stated.
set_option linter.style.longLine false in
/-- The general scheme source is preserved without an absolute-perfect restriction. -/
public theorem native_scheme_complexes_pullback_preserves
    (O : ∀ S : Scheme.{u}, EtaleStructureSource S) (L : EtalePullbackSystem O)
    (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (D : ProperComplexesSituation.{u}) (T T' : MathlibExt.AlgebraicGeometry.ProperComplexFamilySources.FamilyTest D) (h : T ⟶ T') :
  MathlibExt.AlgebraicGeometry.ProperComplexFamilySources.ComplexesPullbackSource L J h where
  preserves E hE := ⟨relative h L J E hE.1, fibres h L E hE.2⟩
