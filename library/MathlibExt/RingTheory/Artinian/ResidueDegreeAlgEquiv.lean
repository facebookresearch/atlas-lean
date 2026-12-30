/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RingTheory.Artinian.LocalScalarLength

/-!
# Residue degree under algebra equivalence and surjective local base change

Scalar-preserving isomorphisms of finite Artinian algebras and earned
surjective local base maps retain the canonical prime residue degree
defined in `MathlibExt.RingTheory.Artinian.LocalScalarLength`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u

namespace IsArtinianRing

/-- An algebra equivalence of finite Artinian rings preserves the residue degree
at corresponding primes. -/
theorem residueDegreeAtPrime_algEquiv
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [IsLocalRing R]
    [Algebra R A] [Algebra R B] [Module.Finite R A] [Module.Finite R B]
    [IsArtinianRing A] [IsArtinianRing B]
    (e : A ≃ₐ[R] B) (p : PrimeSpectrum A) (q : PrimeSpectrum B)
    (hp : p.asIdeal = q.asIdeal.comap e.toRingHom) :
    residueDegreeAtPrime R A p = residueDegreeAtPrime R B q := by
  let K := Localization.AtPrime p.asIdeal
  let L := Localization.AtPrime q.asIdeal
  let : Module.Finite R K := primeLocalizationFinite R A p
  let : Module.Finite R L := primeLocalizationFinite R B q
  let : IsLocalHom (algebraMap R K) := primeLocalizationIsLocalHom R A p
  let : IsLocalHom (algebraMap R L) := primeLocalizationIsLocalHom R B q
  let el : K ≃ₐ[R] L := Localization.localAlgEquiv p.asIdeal q.asIdeal e hp
  let er := IsLocalRing.ResidueField.mapAlgEquiv' el
  exact er.toLinearEquiv.finrank_eq

end IsArtinianRing

namespace IsArtinianRing

/-- A genuine surjective local base scalar has degree one on its canonical residue fields. -/
theorem residueField_algebraMap_bijective_of_surjective
    {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    (h : Function.Surjective (algebraMap R S)) :
    Function.Bijective (algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)) := by
  refine ⟨RingHom.injective _, ?_⟩
  intro s
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective s
  obtain ⟨r, rfl⟩ := h s
  exact ⟨IsLocalRing.residue R r, IsLocalRing.ResidueField.algebraMap_residue r⟩

/-- The actual prime residue degree is unchanged by an earned original surjective local base map. -/
theorem residueDegreeAtPrime_surjective_base
    {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    [Module.Finite S A] [IsArtinianRing A]
    (h : Function.Surjective (algebraMap R S)) (p : PrimeSpectrum A) :
    letI : Module.Finite R S := Module.Finite.of_surjective (Algebra.linearMap R S) h
    letI : Module.Finite R A := Module.Finite.trans S A
    residueDegreeAtPrime R A p = residueDegreeAtPrime S A p := by
  let : Module.Finite R S := Module.Finite.of_surjective (Algebra.linearMap R S) h
  let : Module.Finite R A := Module.Finite.trans S A
  let L := Localization.AtPrime p.asIdeal
  let : Module.Finite S L := primeLocalizationFinite S A p
  let : Module.Finite R L := primeLocalizationFinite R A p
  let : IsLocalHom (algebraMap S L) := primeLocalizationIsLocalHom S A p
  let : IsLocalHom (algebraMap R L) := primeLocalizationIsLocalHom R A p
  let K₀ := IsLocalRing.ResidueField R
  let K₁ := IsLocalRing.ResidueField S
  let K₂ := IsLocalRing.ResidueField L
  let : Module.Finite K₀ K₁ := Module.Finite.of_surjective (Algebra.linearMap K₀ K₁)
    (residueField_algebraMap_bijective_of_surjective h).surjective
  have h₁ : Module.finrank K₀ K₁ = 1 :=
    Module.finrank_of_bijective_algebraMap (residueField_algebraMap_bijective_of_surjective h)
  have ht := Module.finrank_mul_finrank K₀ K₁ K₂
  simpa only [h₁, one_mul, residueDegreeAtPrime, K₀, K₁, K₂, L] using! ht.symm

end IsArtinianRing

namespace IsArtinianRing

/-- Residue degree is preserved under a scalar-preserving algebra equivalence
and a surjective local base change. -/
theorem residueDegreeAtPrime_algEquiv_surjective_base
    {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra R A] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
    [Module.Finite R A] [Module.Finite S B] [IsArtinianRing A] [IsArtinianRing B]
    (h : Function.Surjective (algebraMap R S)) (e : A ≃ₐ[R] B)
    (p : PrimeSpectrum A) (q : PrimeSpectrum B) (hp : p.asIdeal = q.asIdeal.comap e.toRingHom) :
    letI : Module.Finite R S := Module.Finite.of_surjective (Algebra.linearMap R S) h
    letI : Module.Finite R B := Module.Finite.trans S B
    residueDegreeAtPrime R A p = residueDegreeAtPrime S B q := by
  let : Module.Finite R S := Module.Finite.of_surjective (Algebra.linearMap R S) h
  let : Module.Finite R B := Module.Finite.trans S B
  exact (residueDegreeAtPrime_algEquiv e p q hp).trans (residueDegreeAtPrime_surjective_base h q)

end IsArtinianRing
