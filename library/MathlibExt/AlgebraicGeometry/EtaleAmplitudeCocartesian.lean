/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralCoefficientHyperdescentModels
public import MathlibExt.AlgebraicTopology.OrdinaryShadowLocalization
public import MathlibExt.AlgebraicTopology.FullCocartesianRestriction
import MathlibExt.AlgebraicGeometry.ConstructibleFibreClosure.Strata
import MathlibExt.AlgebraicGeometry.ConstructibleTransitionTests.BaseTest

/-!
# Cocartesian transport of bounded constructible complexes in fixed amplitude

The ordinary localization detects cohomology of the endpoint of a lift.
The lift itself and all its relative outer horn fillers come from the original family.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.GeneralCoefficientHyperdescentModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open GeneralArcCoverModels GeneralEtaleCoherentFamilies
open GeneralEtaleCoefficientModels GeneralEtalePullbackCoherence
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open MathlibExt.AlgebraicTopology.FullCocartesianRestriction
open scoped Simplicial

variable (Λ : Type) [Ring Λ]
  [∀ Y : _root_.AlgebraicGeometry.Scheme.{0},
    HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {Y Z : _root_.AlgebraicGeometry.Scheme.{0}} (f : Y ⟶ Z), EtalePullbackSource Λ f)
  (U : ∀ Y : _root_.AlgebraicGeometry.Scheme.{0},
    EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource Y)
  (C : CoefficientPseudofunctorSource Λ S U) (D : DerivedCoefficientFamily Λ S U C)

omit [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)] in
private lemma exact_pull {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
    (GeneralEtaleCoefficientModels.pullback Λ (S f)).PreservesHomology := by
  have : PreservesFiniteLimits (GeneralEtaleCoefficientModels.pullback Λ (S f)) := (S f).leftExact
  have := (GeneralEtalePullbackCoherence.adjunction Λ S f).isLeftAdjoint
  infer_instance

private lemma pull_condition (x : CoefficientFamilies Λ S U C) {b : QcqsSchemeᵒᵖ}
    (f : x.base ⟶ b) (K : CoefficientComplexes Λ b.unop.scheme)
    (hi : ∀ j : ℤ, Nonempty ((sourceComplex Λ S U C (x.transport f)).homology j ≅ K.homology j))
    (n : ℕ) (hx : IsBoundedConstructible Λ S x.base.unop (sourceComplex Λ S U C x) ∧
      InAmplitude Λ (sourceComplex Λ S U C x) (-(n : ℤ)) n) :
    IsBoundedConstructible Λ S b.unop K ∧ InAmplitude Λ K (-(n : ℤ)) n := by
  let F := GeneralEtaleCoefficientModels.pullback Λ (S f.unop)
  have : F.PreservesHomology := exact_pull Λ S f.unop
  let A := sourceComplex Λ S U C x
  have hp : sourceComplex Λ S U C (x.transport f) = (complexPullback Λ (S f.unop)).obj A :=
    _root_.CategoryTheory.Functor.congr_obj (ConstructibleTransitionTests.transport_eq Λ S U C f)
      x.fiber
  rw [hp] at hi
  refine ⟨ConstructibleFibreClosure.bounded_inverse_image Λ S f.unop A K hx.1 hi, ?_⟩
  let e (j : ℤ) : K.homology j ≅ F.obj (A.homology j) :=
    (hi j).some.symm ≪≫ (A.sc j).mapHomologyIso F
  exact fun j hj => (F.map_isZero (hx.2 j hj)).of_iso (e j)

private lemma representative_source (x : CoefficientFamilies Λ S U C) :
    representative Λ S U C D (D.source.app _ (nerveEquiv.symm x)) = x := by
  exact congrArg (fun a : (nerve (CoefficientFamilies Λ S U C)) _⦋0⦌ => a.obj 0)
    ((Equiv.ofBijective (D.source.app (op ⦋0⦌)) D.source_objects).symm_apply_apply
      (nerveEquiv.symm x))

/-- The same native fixed-amplitude family has all actual cocartesian transports. -/
public theorem native_amplitude_cocartesian (n : ℕ) :
    CocartesianFibration (amplitudeProjection Λ S U C D n) := by
  apply restrictFibration _ D.cocartesian
  intro e he hx
  obtain ⟨a, b, e, rfl⟩ := SSet.Edge.exists_of_simplex e
  rw [e.src_eq] at hx
  rw [e.tgt_eq]
  obtain ⟨x, rfl⟩ := D.source_objects.2 a
  obtain ⟨z, rfl⟩ := D.source_objects.2 b
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, hf⟩ := ConstructibleTransitionTests.exists_transport Λ S U C D e he
  unfold IsAmplitudeVertex IsConstructibleVertex at hx ⊢
  rw [representative_source] at hx ⊢
  exact pull_condition Λ S U C x f _ hf n hx

end MathlibExt.AlgebraicGeometry.GeneralCoefficientHyperdescentModels
