/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RingTheory.Artinian.ModuleLocalizationDecomposition
public import MathlibExt.RingTheory.Artinian.LocalScalarLength

/-!
# Residue-weighted scalar length of the actual whole Artinian module

The canonical module decomposition is constructed from the original ring
decomposition and real tensor-localization maps. Every local map is the
original finite integral scalar map, so the existing local scalar length
theorem computes its literal residue-field degree. Zero and infinite
module lengths remain; no source-stalk finiteness or sum outcome is input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace IsArtinianRing
universe r a m
variable (R : Type r) (A : Type a) [CommRing R] [CommRing A] [Algebra R A]
variable [Module.Finite R A] [IsArtinianRing A] [IsLocalRing R]
variable (M : Type m) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Whole original scalar length is the sum of ALL actual local module lengths with literal residue degrees. -/
theorem module_length_eq_sum_primeSpectrum_mul_residueDegree :
    letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
    Module.length R M = ∑ p : PrimeSpectrum A,
      Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) *
        (residueDegreeAtPrime R A p : ℕ∞) := by
  classical
  let : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
  refine (module_length_eq_sum_primeSpectrum A M R).trans (Finset.sum_congr rfl ?_)
  intro p _
  let : Module.Finite R (Localization.AtPrime p.asIdeal) := primeLocalizationFinite R A p
  let : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) := primeLocalizationIsLocalHom R A p
  have h := IsLocalRing.length_restrictScalars R (Localization.AtPrime p.asIdeal)
    (LocalizedModule p.asIdeal.primeCompl M)
  rw [Module.length_eq_finrank] at h
  exact h

omit [Module.Finite R A] [IsLocalRing R] in
/-- Local finite length is earned from the WHOLE finite module and actual Artinian localization. -/
theorem localized_length_ne_top_of_whole_finite
    [Module.Finite R M] (p : PrimeSpectrum A) :
    Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) ≠ ⊤ := by
  let : Module.Finite R (LocalizedModule p.asIdeal.primeCompl M) :=
    localizedModule_finite_of_whole_module A M R p
  let : Module.Finite (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) :=
    Module.Finite.of_restrictScalars_finite R (Localization.AtPrime p.asIdeal) _
  exact Module.length_ne_top

/-- The actual whole finite module has the literal natural-valued sum of ALL local lengths and residue degrees. -/
theorem module_length_toNat_eq_sum_primeSpectrum_mul_residueDegree
    [Module.Finite R M] :
    letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
    (Module.length R M).toNat = ∑ p : PrimeSpectrum A,
      (Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M)).toNat *
        residueDegreeAtPrime R A p := by
  classical
  let : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
  have hcast : Module.length R M = ((∑ p : PrimeSpectrum A,
      (Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M)).toNat *
        residueDegreeAtPrime R A p : ℕ) : ℕ∞) := by
    rw [module_length_eq_sum_primeSpectrum_mul_residueDegree R A M, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_mul, ENat.natCast_toNat_eq_self.mpr (localized_length_ne_top_of_whole_finite R A M p)]
  simpa only [ENat.toNat_natCast] using congrArg ENat.toNat hcast

end IsArtinianRing
