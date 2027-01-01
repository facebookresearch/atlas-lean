/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Length

/-!
# The canonical localization decomposition of an actual Artinian module

The original Artinian ring decomposes into its actual prime localizations.
Tensoring that genuine ring equivalence with the unchanged module and using
finite tensor-product distribution constructs its actual module
decomposition. Its coordinate is the original localization unit. Scalar
length over any original base ring is then the full sum of local lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped TensorProduct BigOperators

namespace IsArtinianRing
universe u m r
variable (A : Type u) [CommRing A] [IsArtinianRing A]
variable (M : Type m) [AddCommGroup M] [Module A M]

/-- The unchanged original module is canonically the product of ALL its actual prime localizations. -/
def modulePiLocalizationEquiv :
    M ≃ₗ[A] ∀ p : PrimeSpectrum A, LocalizedModule p.asIdeal.primeCompl M := by
  classical
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
  let e := (PrimeSpectrum.toPiLocalizationEquiv A).toLinearEquiv
  exact (TensorProduct.lid A M).symm.trans
    ((e.rTensor M).trans
      ((TensorProduct.piLeft A M (fun p : PrimeSpectrum A => Localization.AtPrime p.asIdeal)).trans
        (LinearEquiv.piCongrRight fun p : PrimeSpectrum A =>
          (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M).symm.restrictScalars A)))

/-- Each coordinate is the literal original module localization unit at that actual prime. -/
theorem modulePiLocalizationEquiv_unit (x : M) (p : PrimeSpectrum A) :
    modulePiLocalizationEquiv A M x p = LocalizedModule.mkLinearMap p.asIdeal.primeCompl M x := by
  classical
  simp [modulePiLocalizationEquiv, TensorProduct.piLeft]

/-- Every actual prime localization is reached by the original module localization unit in the Artinian case. -/
theorem moduleLocalize_surjective (p : PrimeSpectrum A) :
    Function.Surjective (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) := by
  classical
  intro x
  obtain ⟨m, hm⟩ := (modulePiLocalizationEquiv A M).surjective (Pi.single p x)
  refine ⟨m, ?_⟩
  rw [← modulePiLocalizationEquiv_unit A M m p]
  simpa using congrArg (fun f => f p) hm

/-- The canonical decomposition is linear for the actual inherited original base-ring localization action. -/
def modulePiLocalizationEquivOver
    (R : Type r) [CommRing R] [Algebra R A] [Module R M] [IsScalarTower R A M] :
    M ≃ₗ[R] ∀ p : PrimeSpectrum A, LocalizedModule p.asIdeal.primeCompl M :=
  (modulePiLocalizationEquiv A M).restrictScalars R

/-- Local finiteness over the original base follows from the WHOLE module and its surjective unit. -/
theorem localizedModule_finite_of_whole_module
    (R : Type r) [CommRing R] [Algebra R A] [Module R M] [IsScalarTower R A M]
    [Module.Finite R M] (p : PrimeSpectrum A) :
    Module.Finite R (LocalizedModule p.asIdeal.primeCompl M) :=
  Module.Finite.of_surjective ((LocalizedModule.mkLinearMap p.asIdeal.primeCompl M).restrictScalars R)
    (moduleLocalize_surjective A M p)

/-- Full scalar length is the sum of ALL actual local module lengths, including zero and infinity. -/
theorem module_length_eq_sum_primeSpectrum
    (R : Type r) [CommRing R] [Algebra R A] [Module R M] [IsScalarTower R A M] :
    letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
    Module.length R M = ∑ p : PrimeSpectrum A, Module.length R (LocalizedModule p.asIdeal.primeCompl M) := by
  classical
  let : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
  have h := (modulePiLocalizationEquivOver A M R).length_eq
  rw [Module.length_pi_of_fintype] at h
  exact h

end IsArtinianRing
