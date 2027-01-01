/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PseudoCoherentAffineResolution

/-!
# Tests for finite projective resolutions of pseudo-coherent affine complexes
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources

universe u

variable (B : CommRingCat.{u})

-- The resolution of a pseudo-coherent complex computes its homology.
example (K : CochainComplex (ModuleCat.{u} B) ℤ) (h : IsPseudoCoherentComplex B K) (i : ℤ) :
    Nonempty ((native_pseudo_coherent_affine_resolution B K h).complex.homology i ≅
      K.homology i) := by
  have := (native_pseudo_coherent_affine_resolution B K h).quasiIso
  exact ⟨isoOfQuasiIsoAt (native_pseudo_coherent_affine_resolution B K h).augmentation i⟩

-- A bounded complex of finite projective modules is its own approximation.
example (P : StrictPerfectComplex B) : IsPseudoCoherentComplex B P.complex :=
  fun _ ↦ ⟨P, 𝟙 _, fun _ _ ↦ inferInstance⟩

/-- The complex with zero differentials and the ring itself in the degrees satisfying `p`. -/
private def ringIn (p : ℤ → Prop) [DecidablePred p] : CochainComplex (ModuleCat.{u} B) ℤ where
  X i := if p i then ModuleCat.of B B else ModuleCat.of B PUnit
  d _ _ := 0

private lemma ringIn_X (p : ℤ → Prop) [DecidablePred p] {i : ℤ} (hi : p i) :
    (ringIn B p).X i = ModuleCat.of B B :=
  ite_eq_left hi

private lemma isZero_ringIn_X (p : ℤ → Prop) [DecidablePred p] {i : ℤ} (hi : ¬ p i) :
    IsZero ((ringIn B p).X i) :=
  (ModuleCat.isZero_of_subsingleton (ModuleCat.of B PUnit)).of_iso (eqToIso (ite_eq_right hi))

private lemma finite_projective_ringIn_X (p : ℤ → Prop) [DecidablePred p] (i : ℤ) :
    Module.Finite B ((ringIn B p).X i) ∧ Module.Projective B ((ringIn B p).X i) := by
  by_cases hi : p i
  · rw [ringIn_X B p hi]
    exact ⟨inferInstance, inferInstance⟩
  · have := ModuleCat.subsingleton_of_isZero (isZero_ringIn_X B p hi)
    exact ⟨inferInstance, inferInstance⟩

private def ringInHom (m : ℤ) :
    ringIn B (fun i ↦ m ≤ i ∧ i ≤ 0) ⟶ ringIn B (fun i ↦ i ≤ 0) where
  f i := if h : m ≤ i then (eqToIso (by simp [ringIn, h])).hom else 0
  comm' _ _ _ := by simp [ringIn]

private lemma isIso_ringInHom_f {m i : ℤ} (hi : m ≤ i) : IsIso ((ringInHom B m).f i) := by
  rw [show (ringInHom B m).f i = Iso.hom _ from dite_eq_left hi]
  exact Iso.isIso_hom _

attribute [local instance] HasDerivedCategory.standard in
-- The ring in every degree `≤ 0`, with zero differentials, is pseudo-coherent.
private lemma isPseudoCoherentComplex_ringIn :
    IsPseudoCoherentComplex B (ringIn B (fun i ↦ i ≤ 0)) := by
  intro m
  refine ⟨{
    complex := ringIn B (fun i ↦ m - 1 ≤ i ∧ i ≤ 0)
    lower := m - 1
    upper := 0
    outside i hi := isZero_ringIn_X B _ (by omega)
    finite i := (finite_projective_ringIn_X B _ i).1
    projective i := (finite_projective_ringIn_X B _ i).2 },
    DerivedCategory.Q.map (ringInHom B (m - 1)), fun i hi ↦ ?_⟩
  have : QuasiIsoAt (ringInHom B (m - 1)) i := by
    rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
    let φ := (shortComplexFunctor' _ _ (i - 1) i (i + 1)).map (ringInHom B (m - 1))
    have : IsIso φ.τ₁ := isIso_ringInHom_f B (by omega)
    have : IsIso φ.τ₂ := isIso_ringInHom_f B (by omega)
    have : IsIso φ.τ₃ := isIso_ringInHom_f B (by omega)
    exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ
  exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ i) _).2
    ((quasiIsoAt_iff_isIso_homologyMap _ _).1 this)

-- Its resolution is nonzero in every degree `≤ 0`, so a resolution need not be bounded below.
example [Nontrivial B] (i : ℤ) (hi : i ≤ 0) :
    ¬ IsZero ((native_pseudo_coherent_affine_resolution B _
      (isPseudoCoherentComplex_ringIn B)).complex.X i) := by
  let R := native_pseudo_coherent_affine_resolution B _ (isPseudoCoherentComplex_ringIn B)
  intro h
  have := R.quasiIso
  have h₁ : (ringIn B (fun i ↦ i ≤ 0)).ExactAt i := (exactAt_iff_isZero_homology _ _).2
    ((ShortComplex.isZero_homology_of_isZero_X₂ _ h).of_iso (isoOfQuasiIsoAt R.augmentation i).symm)
  rw [exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)] at h₁
  have h₂ : IsZero ((ringIn B (fun i ↦ i ≤ 0)).X i) := h₁.isZero_X₂ rfl rfl
  rw [ringIn_X B (fun i ↦ i ≤ 0) hi] at h₂
  exact not_subsingleton B (ModuleCat.subsingleton_of_isZero h₂)
