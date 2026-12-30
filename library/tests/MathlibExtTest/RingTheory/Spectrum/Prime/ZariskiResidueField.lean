/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Spectrum.Prime.ZariskiResidueField
import Mathlib.RingTheory.Int.Basic

/-! Tests of the description of the prime spectrum and its residue fields. -/

open PrimeSpectrum

-- The zero ring has no primes.
example : IsEmpty (PrimeSpectrum PUnit) :=
  (zariski_and_residueField PUnit).2.2.2.2.2 inferInstance

-- Inverting zero leaves no primes, since every prime contains zero.
example : IsEmpty (PrimeSpectrum (Localization.Away (0 : ℤ))) := by
  obtain ⟨e, -⟩ := (zariski_and_residueField ℤ).2.2.2.1 0
  exact ⟨fun q ↦ (e q).2 (zero_mem _)⟩

-- A prime of `ℤ[1/2]` contracts to a prime of `ℤ` not containing `2`.
example (q : PrimeSpectrum (Localization.Away (2 : ℤ))) :
    (2 : ℤ) ∉ q.asIdeal.comap (algebraMap ℤ (Localization.Away (2 : ℤ))) := by
  obtain ⟨e, he⟩ := (zariski_and_residueField ℤ).2.2.2.1 2
  exact he q ▸ (e q).2

-- The primes containing `2` form a closed set.
example : IsClosed {p : PrimeSpectrum ℤ | Ideal.span {2} ≤ p.asIdeal} :=
  ((zariski_and_residueField ℤ).2.1 _).mpr ⟨_, rfl⟩

-- The isomorphism with the fraction field is compatible with the maps from `ℤ`.
example (p : PrimeSpectrum ℤ) (n : ℤ) (hn : n ∈ p.asIdeal) :
    algebraMap ℤ (FractionRing (ℤ ⧸ p.asIdeal)) n = 0 := by
  obtain ⟨e⟩ := ((zariski_and_residueField ℤ).2.2.2.2.1 p).2
  rw [← e.commutes, Ideal.algebraMap_residueField_eq_zero.mpr hn, map_zero]

#print axioms PrimeSpectrum.zariski_and_residueField
