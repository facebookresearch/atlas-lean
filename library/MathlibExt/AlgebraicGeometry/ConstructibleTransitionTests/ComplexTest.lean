/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.GrothendieckTransport.LocalizedTest
public import MathlibExt.AlgebraicGeometry.GeneralEtaleCoherentFamilies
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Testing the family of complexes by cohomology

Identify transport using the object and arrow equalities of the prescribed
pseudofunctor. Finite-limit preservation and the ordinary adjunction imply
that termwise inverse image preserves quasi-isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.Grothendieck
open MathlibExt.AlgebraicGeometry GeneralArcCoverModels GeneralEtaleCoefficientModels
open GeneralEtaleCoherentFamilies GeneralEtalePullbackCoherence

namespace MathlibExt.AlgebraicGeometry.ConstructibleTransitionTests

variable (Λ : Type) [Ring Λ]
  [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), EtalePullbackSource Λ f)
  (U : ∀ X : Scheme.{0}, EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource X)
  (C : CoefficientPseudofunctorSource Λ S U)

/-- The literal family weak maps, as a morphism property of the source. -/
public abbrev weak : MorphismProperty (CoefficientFamilies Λ S U C) :=
  fun _ _ h ↦ IsFamilyWeak Λ S U C h

private lemma reindex {A B A' B' : Cat.{1, 2}} (e : A = A') (d : B = B')
    (f : A ⥤ B) (g : A' ⥤ B') (h : HEq f g) :
    f ⋙ (eqToHom d).toFunctor = (eqToHom e).toFunctor ⋙ g := by
  subst A' B'
  obtain rfl := eq_of_heq h
  rfl

omit [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)] in
/-- Transport read in the specified target category is termwise inverse
image of the complex read in the specified source category. -/
public lemma transport_eq {a b : QcqsSchemeᵒᵖ} (g : a ⟶ b) :
    (C.functor.map g.toLoc).toFunctor ⋙ (eqToHom (C.object b)).toFunctor =
      (eqToHom (C.object a)).toFunctor ⋙ complexPullback Λ (S g.unop) :=
  reindex _ _ _ _ (C.transport g)

private lemma map_quasiIso {a b : QcqsSchemeᵒᵖ} (g : a ⟶ b)
    {X Y : C.functor.obj ⟨a⟩} (u : X ⟶ Y)
    (hu : QuasiIso ((eqToHom (C.object a)).toFunctor.map u)) :
    QuasiIso ((eqToHom (C.object b)).toFunctor.map ((C.functor.map g.toLoc).toFunctor.map u)) := by
  have : PreservesFiniteLimits (GeneralEtaleCoefficientModels.pullback Λ (S g.unop)) :=
    (S g.unop).leftExact
  have : (GeneralEtaleCoefficientModels.pullback Λ (S g.unop)).IsLeftAdjoint :=
    (adjunction Λ S g.unop).isLeftAdjoint
  have hi : QuasiIso ((complexPullback Λ (S g.unop)).map
      ((eqToHom (C.object a)).toFunctor.map u)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _
      (GeneralEtaleCoefficientModels.pullback Λ (S g.unop))
  have e := CategoryTheory.Functor.congr_hom (transport_eq Λ S U C g) u
  simp only [CategoryTheory.Functor.comp_map] at e
  rw [e]
  erw [quasiIso_iff_comp_left, quasiIso_iff_comp_right]
  exact hi

private lemma comparison_quasiIso {X Y : CoefficientFamilies Λ S U C} (h : X ⟶ Y)
    (hh : weak Λ S U C h) {b : QcqsSchemeᵒᵖ} (g : Y.base ⟶ b) :
    QuasiIso ((eqToHom (C.object b)).toFunctor.map (comparison h g)) := by
  have hi := map_quasiIso Λ S U C g h.fiber hh.2
  change QuasiIso ((eqToHom (C.object b)).toFunctor.map
    ((C.functor.mapComp h.base.toLoc g.toLoc).hom.toNatTrans.app X.fiber ≫
      (C.functor.map g.toLoc).toFunctor.map h.fiber ≫ 𝟙 _))
  erw [Category.comp_id, CategoryTheory.Functor.map_comp]
  erw [quasiIso_iff_comp_left]
  exact hi

/-- Any weak arrow has weak vertical comparison after arbitrary further
transport, by exactness of ordinary étale inverse image. -/
public lemma weak_vertical {X Y : CoefficientFamilies Λ S U C} (h : X ⟶ Y)
    (hh : weak Λ S U C h) {b : QcqsSchemeᵒᵖ} (g : Y.base ⟶ b) :
    weak Λ S U C (vertical (comparison h g)) := by
  refine ⟨show IsIso (𝟙 b) by infer_instance, ?_⟩
  have hi := comparison_quasiIso Λ S U C h hh g
  change QuasiIso ((eqToHom (C.object b)).toFunctor.map
    ((C.functor.mapId ⟨b⟩).hom.toNatTrans.app _ ≫ comparison h g))
  erw [CategoryTheory.Functor.map_comp]
  erw [quasiIso_iff_comp_left]
  exact hi

/-- Test a fibre in degree `n` by the cohomology sheaf of its actual complex. -/
public noncomputable abbrev cohomology (b : QcqsSchemeᵒᵖ) (n : ℤ) :
    C.functor.obj ⟨b⟩ ⥤ CoefficientSheaves Λ b.unop.scheme :=
  (eqToHom (C.object b)).toFunctor ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- For every destination and integer degree the corresponding family
of cohomology tests inverts all weak arrows of the coefficient family. -/
public lemma weak_test (b : QcqsSchemeᵒᵖ) (n : ℤ) :
    (weak Λ S U C).IsInvertedBy (fibreTest (cohomology Λ S U C b n)) := by
  intro X Y h hh
  have := hh.1
  apply fibreTest_isIso
  intro g
  have hi := comparison_quasiIso Λ S U C h hh g
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp
    ((quasiIso_iff _).mp hi n)

end MathlibExt.AlgebraicGeometry.ConstructibleTransitionTests
