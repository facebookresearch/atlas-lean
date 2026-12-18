/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.IntegralClosure.Subintegral
import Mathlib.Algebra.Ring.Prod
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Tests for subintegral algebras

* A ring over itself is subintegral.
* The quotient of a ring by its nilradical is subintegral, although its structure map need not
  be injective.
* `ℚ` is not subintegral over `ℤ`: it is not integral over `ℤ`.
* For a field `K`, the product `K × K` is not subintegral over `K`: two prime ideals of `K × K`
  contract to the zero ideal of `K`.
-/

namespace Algebra.IsSubintegralTests

-- A ring over itself is subintegral.
example (A : Type*) [CommRing A] : Algebra.IsSubintegral A A where
  isIntegral := Algebra.isIntegral_of_surjective fun a => ⟨a, rfl⟩
  bijective_comap := Function.bijective_id
  bijective_residueFieldMap _ :=
    (RingHom.surjectiveOnStalks_of_surjective fun a => ⟨a, rfl⟩).residueFieldMap_bijective _ _ rfl

-- The quotient by the nilradical is subintegral, although `A → A ⧸ nilradical A` need not be
-- injective.
example (A : Type*) [CommRing A] : Algebra.IsSubintegral A (A ⧸ nilradical A) where
  isIntegral := Algebra.isIntegral_of_surjective Ideal.Quotient.mk_surjective
  bijective_comap := PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical le_rfl
  bijective_residueFieldMap _ :=
    (RingHom.surjectiveOnStalks_of_surjective
      Ideal.Quotient.mk_surjective).residueFieldMap_bijective _ _ rfl

-- `ℚ` is not integral over `ℤ`, so it is not subintegral over `ℤ`.
example : ¬ Algebra.IsSubintegral ℤ ℚ := by
  intro h
  obtain ⟨n, hn⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (h.isIntegral.isIntegral (1 / 2 : ℚ))
  have h2 : (2 * n : ℚ) = 1 := by
    rw [show (n : ℚ) = algebraMap ℤ ℚ n from rfl, hn]
    norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

-- Two different prime ideals of `K × K` contract to the zero ideal of the field `K`.
example (K : Type*) [Field K] : ¬ Algebra.IsSubintegral K (K × K) := by
  intro h
  let p₁ : PrimeSpectrum (K × K) := ⟨RingHom.ker (RingHom.fst K K), RingHom.ker_isPrime _⟩
  let p₂ : PrimeSpectrum (K × K) := ⟨RingHom.ker (RingHom.snd K K), RingHom.ker_isPrime _⟩
  have hne : p₁ ≠ p₂ := by
    intro he
    have hmem : ((0 : K), (1 : K)) ∈ p₁.asIdeal := by simp [p₁]
    rw [he] at hmem
    simp [p₂] at hmem
  exact hne (h.bijective_comap.1 (Subsingleton.elim _ _))

end Algebra.IsSubintegralTests
