/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicRadical

/-!
# A discrete valuation at a locally principal prime

In a Noetherian domain, to obtain a discrete valuation at a prime, use a nonzero generator after
localisation at that prime. We check divisibility after clearing factors outside the prime.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Elliptic WithZero IsDedekindDomain IsLocalRing

variable {A K : Type} [CommRing A] [IsDomain A] [Field K]

omit [IsDomain A] in
private theorem principal_local {P : Ideal A} [P.IsPrime] {q : A} (hq : q ∈ P)
    (hd : ∀ a ∈ P, ∃ b ∉ P, q ∣ b * a) :
    let L := Localization.AtPrime P
    maximalIdeal L = Ideal.span {algebraMap A L q} := by
  intro L
  let i := algebraMap A L
  have he : P.map i = (Ideal.span {q}).map i := by
    have hle : Ideal.span {q} ≤ P := by rw [Ideal.span_singleton_le_iff_mem]; exact hq
    apply le_antisymm _ (Ideal.map_mono hle)
    refine Ideal.map_le_iff_le_comap.mpr (fun a ha => ?_)
    obtain ⟨b, hb, h⟩ := hd a ha
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L _ _).mpr
      ⟨b, hb, Ideal.mem_span_singleton.mpr h⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L, he, Ideal.map_span, Set.image_singleton]

/-- In a Noetherian domain, if `q ≠ 0` generates a prime after localisation there, some discrete
valuation of the fraction field gives `q` order one and all elements outside the prime order
zero. -/
theorem place_of_principal [IsNoetherianRing A] (K : Type) [Field K] [Algebra A K]
    [IsFractionRing A K] {P : Ideal A} [P.IsPrime] {q : A} (hne : q ≠ 0) (hq : q ∈ P)
    (hd : ∀ a ∈ P, ∃ b ∉ P, q ∣ b * a) :
    ∃ v : DV K, v (algebraMap A K q) = exp (-1) ∧ ∀ a ∉ P, v (algebraMap A K a) = 1 := by
  let L := Localization.AtPrime P
  let i := algebraMap A L
  have hi := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  have hq' : i q ≠ 0 := (map_ne_zero_iff _ hi).mpr hne
  have hm : maximalIdeal L = Ideal.span {i q} := principal_local hq hd
  have hn : maximalIdeal L ≠ ⊥ := by rw [hm, Ne, Ideal.span_singleton_eq_bot]; exact hq'
  have hL : ¬ IsField L := by rw [IsLocalRing.isField_iff_maximalIdeal_eq]; exact hn
  have hdvr : IsDiscreteValuationRing L := by
    apply ((IsDiscreteValuationRing.TFAE L hL).out 1 5).mpr
    exact ⟨_, hm⟩
  let M := FractionRing L
  let m : HeightOneSpectrum L := ⟨maximalIdeal L, inferInstance, hn⟩
  let f := (algebraMap L M).comp i
  have hf : Function.Injective f := (IsFractionRing.injective L M).comp hi
  let g : K →+* M := IsFractionRing.lift hf
  have hg (a : A) : g (algebraMap A K a) = algebraMap L M (i a) :=
    IsFractionRing.lift_algebraMap hf a
  refine ⟨(m.valuation M).comap g, ?_, ?_⟩
  · change m.valuation M (g (algebraMap A K q)) = _
    rw [hg, HeightOneSpectrum.valuation_of_algebraMap]
    exact m.intValuation_singleton hq' hm
  · intro a ha
    change m.valuation M (g (algebraMap A K a)) = _
    rw [hg, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    have hu : IsUnit (i a) := IsLocalization.map_units L (⟨a, ha⟩ : P.primeCompl)
    exact fun h => m.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
