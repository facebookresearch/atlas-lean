/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Flat.ProjectiveDimension
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import MathlibExt.RingTheory.Polynomial.HilbertSyzygy
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Smooth.Flat

/-!
# Projective dimension on a smooth chart

An étale chart over a polynomial ring induces a split surjection onto every module
over a local ring of the chart. We use Hilbert syzygy before extension of scalars.
-/

open CategoryTheory
open MathlibExt.RingTheory.Polynomial.HilbertSyzygyWanted

public section

/-- Let `A` and `R` be commutative rings in `Type`, with `R` a flat, formally
unramified, essentially finite type algebra over `A`. A natural projective dimension
bound on an `R`-module in `Type` restricted to `A` holds over `R` as well.
This uses `ModuleCat.hasProjectiveDimensionLE_tensorProduct_of_flat` and the diagonal
splitting `Algebra.FormallyUnramified.comp_sec`. -/
theorem ModuleCat.hasProjectiveDimensionLE_of_formallyUnramified
    (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Module.Flat A R]
    [Algebra.FormallyUnramified A R] [Algebra.EssFiniteType A R]
    (M : ModuleCat.{0} R) (n : ℕ)
    (h : HasProjectiveDimensionLE ((ModuleCat.restrictScalars (algebraMap A R)).obj M) n) :
    HasProjectiveDimensionLE M n := by
  let := Module.compHom M (algebraMap A R)
  have := IsScalarTower.of_compHom A R M
  obtain ⟨r, hr⟩ : ∃ r : TensorProduct A R M →ₗ[R] M,
      r.comp (Algebra.FormallyUnramified.sec A R M) = LinearMap.id :=
    ⟨_, Algebra.FormallyUnramified.comp_sec A R M⟩
  let e : Retract M (ModuleCat.of R (TensorProduct A R M)) :=
    { i := ModuleCat.ofHom (Algebra.FormallyUnramified.sec A R M)
      r := ModuleCat.ofHom r
      retract := ModuleCat.hom_ext hr }
  have : HasProjectiveDimensionLE (ModuleCat.of R (TensorProduct A R M)) n :=
    ModuleCat.hasProjectiveDimensionLE_tensorProduct_of_flat (ModuleCat.of A M) n h
  exact e.hasProjectiveDimensionLT (n + 1)

/-- At any prime of a smooth commutative algebra over a field, all modules over the
localization have projective dimension bounded by a common natural number. The rings and
modules are in `Type`. The proof uses `Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`
and `hs_mvPolynomial` with the number of variables in the resulting chart. -/
theorem Algebra.Smooth.exists_hasProjectiveDimensionLE_atPrime (k S : Type)
    [Field k] [CommRing S] [Algebra k S] [Algebra.Smooth k S]
    (p : Ideal S) [p.IsPrime] (R : Type) [CommRing R] [Algebra S R]
    [IsLocalization.AtPrime R p] :
    ∃ n : ℕ, ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M n := by
  obtain ⟨f, hf, n, a, _, he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let A := MvPolynomial (Fin n) k
  let B := Localization.Away f
  have hu : IsUnit (algebraMap S R f) := IsLocalization.map_units R (⟨f, hf⟩ : p.primeCompl)
  let : Algebra B R := (IsLocalization.Away.lift f hu).toAlgebra
  have : IsScalarTower S B R :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ (IsLocalization.Away.lift_eq f hu _).symm
  let D := p.primeCompl.map (algebraMap S B)
  have : IsLocalization D R :=
    IsLocalization.isLocalization_of_submonoid_le B R (.powers f) p.primeCompl
      (Submonoid.powers_le.mpr hf)
  let : Algebra A R := ((algebraMap B R).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq' rfl
  have := IsLocalization.flat R D
  have := Algebra.EssFiniteType.of_isLocalization R D
  have := Algebra.FormallyUnramified.of_isLocalization (Rₘ := R) D
  have := Module.Flat.trans A B R
  have := Algebra.EssFiniteType.comp A B R
  have := Algebra.FormallyUnramified.comp A B R
  exact ⟨n, fun M ↦ ModuleCat.hasProjectiveDimensionLE_of_formallyUnramified A R M n
    (hs_mvPolynomial k n _)⟩
