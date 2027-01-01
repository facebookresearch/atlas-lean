/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Local decomposition of a semilocal ring with nil Jacobson radical
-/

public section

namespace MaximalSpectrum

/-- Let `R` be a commutative ring with finitely many maximal ideals, in which each element of
the Jacobson radical is nilpotent. The localization maps give a ring isomorphism from `R`
to the product of its localizations at the maximal ideals, and every prime ideal is maximal.
For the zero ring the product is empty.

Source: [The Stacks Project authors, *The Stacks Project* (version 58aa526, Lemma 10.53.5,
tag 00JA)][stacks-project] (not read; unverified). -/
theorem exists_ringEquiv_piLocalization_and_isMaximal {R : Type*} [CommRing R]
    (hfin : {M : Ideal R | M.IsMaximal}.Finite)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    (∃ e : R ≃+* (Π m : MaximalSpectrum R, LocalizedModule m.asIdeal.primeCompl R),
      ∀ x m, e x m = algebraMap R (Localization.AtPrime m.asIdeal) x) ∧
    ∀ P : Ideal R, P.IsPrime → P.IsMaximal := by
  have hle : sInf {M : Ideal R | M.IsMaximal} ≤ nilradical R := by
    rw [← Ring.jacobson_eq_sInf_isMaximal, nilradical, Ideal.radical_eq_sInf]
    refine le_sInf fun P hP x hx ↦ ?_
    obtain ⟨n, hn⟩ := hnil x hx
    exact hP.2.mem_of_pow_mem n (hn.symm ▸ P.zero_mem)
  have hdisc : DiscreteTopology (PrimeSpectrum R) :=
    PrimeSpectrum.discreteTopology_iff_finite_isMaximal_and_sInf_le_nilradical.mpr
      ⟨hfin.to_subtype, hle⟩
  exact ⟨⟨(toPiLocalizationEquiv R).toRingEquiv, toPiLocalizationEquiv_apply_apply R⟩,
    Ring.krullDimLE_zero_iff.mp
      (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp hdisc).2⟩

end MaximalSpectrum
