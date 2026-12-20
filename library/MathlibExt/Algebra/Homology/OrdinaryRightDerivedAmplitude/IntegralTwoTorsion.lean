/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.KernelCoefficientDimension
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.ShiftedModels
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Integral two-torsion coefficients have ordinary dimension at most one

Multiplication by two is epic on an injective integral module: extend the
map from the free rank-one module along its actual monomorphism `×2`.
The kernel coefficient therefore has ordinary right-derived dimension at
most one by the actual mapped-resolution coefficient sequence.
This supplies a nonexact coefficient functor for the upper-amplitude and
shifted negative-truncation bounds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

namespace ModuleCat.OrdinaryRightDerivedAmplitude

/-- The actual natural endomorphism multiplication by two on integral modules. -/
def multiplyTwo : 𝟭 (ModuleCat.{0} ℤ) ⟶ 𝟭 (ModuleCat.{0} ℤ) :=
  (2 : ℤ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))

/-- The actual two-torsion kernel coefficient functor. -/
abbrev twoTorsion : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  Functor.kernelCoefficient multiplyTwo

/-- Multiplication by two on the integral free rank-one object is monic. -/
lemma multiplyTwo_free_mono :
    Mono ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) := by
  apply (ModuleCat.mono_iff_injective _).2
  intro a b h
  change (2 : ℤ) * a = 2 * b at h
  omega

/-- Injectivity earns the epimorphism of the actual multiplication-by-two
component, rather than assuming divisibility as a model outcome. -/
lemma multiplyTwo_epi_injective (X : ModuleCat.{0} ℤ) (hX : Injective X) :
    Epi (multiplyTwo.app X) := by
  letI : Injective X := hX
  let U := ModuleCat.of ℤ ℤ
  let u : U ⟶ U := (2 : ℤ) • 𝟙 U
  letI : Mono u := multiplyTwo_free_mono
  apply (ModuleCat.epi_iff_surjective _).2
  intro x
  let f : U ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ X x)
  let g : U ⟶ X := Injective.factorThru f u
  have h : u ≫ g = f := Injective.comp_factorThru f u
  have hx : g (2 : ℤ) = x := by
    have h' := congrArg (fun k : U ⟶ X => k (1 : ℤ)) h
    simpa [u, f, ModuleCat.comp_apply] using h'
  refine ⟨g 1, ?_⟩
  change (2 : ℤ) • g 1 = x
  calc
    _ = g ((2 : ℤ) • (1 : ℤ)) := (g.hom.map_smul (2 : ℤ) (1 : ℤ)).symm
    _ = x := by simpa using hx

/-- The ordinary right-derived dimension of integral two-torsion is at most one. -/
lemma twoTorsion_dimensionLE_one :
    twoTorsion.HasOrdinaryRightDerivedDimensionLE 1 :=
  Functor.kernelCoefficient_hasOrdinaryRightDerivedDimensionLE_one multiplyTwo
    multiplyTwo_epi_injective

/-- Actual termwise-injective integral models acquire the sharp ordinary
dimension-one upper bound under the two-torsion coefficient functor. -/
lemma twoTorsion_mappedInjectiveModel_upper_isZero
    (K I : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    [∀ j : ℤ, Injective (I.X j)] (q : K ⟶ I) [QuasiIso q]
    (a : ℤ) (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + 1 < n) :
    IsZero (((twoTorsion.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  apply twoTorsion.mappedInjectiveModel_upper_isZero twoTorsion_dimensionLE_one K I q a hK n
  simpa using hn

/-- The real shifted negative good truncation has no two-torsion-model
cohomology above degree `-2`; no lower bound on the source is assumed. -/
lemma twoTorsion_truncLE_negOne_shiftTwo_isZero
    (A I : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    [∀ j : ℤ, Injective (I.X j)]
    (q : (A.truncLE (-1))⟦(2 : ℤ)⟧ ⟶ I) [QuasiIso q]
    (n : ℤ) (hn : -2 < n) :
    IsZero (((twoTorsion.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  apply twoTorsion.mappedInjectiveModel_truncLE_negOne_shiftTwo_isZero
    twoTorsion_dimensionLE_one A I q n
  simpa using hn

end ModuleCat.OrdinaryRightDerivedAmplitude
