/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_PowerSeries_exists_isRegularLocalRing_isRegularRing_ringKrullDim_le_two_of_isDiscreteValuationRing.lean`
and
`P2M/Sol/S_PowerSeries_exists_isRegularLocalRing_isRegularRing_ringKrullDim_le_two_of_isDiscreteValuationRing.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
import MathlibExt.RingTheory.PowerSeries.RegularLocalRing
import MathlibExt.RingTheory.MvPowerSeries.AdicComplete
import MathlibExt.RingTheory.RegularLocalRing.IsDomain
import MathlibExt.RingTheory.RegularLocalRing.UFD
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Power series over a discrete valuation ring

Power series over a complete discrete valuation ring form a regular local
ring of Krull dimension at most two, and hence a regular ring. The natural
map from the coefficient ring is local, and a natural number that lies in
the maximal ideal of the coefficient ring, without being zero there, keeps
both properties in the power series ring.
-/

@[expose] public section

open IsLocalRing

namespace PowerSeriesDVRRegularAux

/-- A regular local ring of Krull dimension at most two is a regular ring. -/
private theorem isRegularRing_of_ringKrullDim_le_two
    (R : Type*) [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R ≤ 2) :
    IsRegularRing R := by
  haveI : IsDomain R := IsRegularLocalRing.isDomain R
  haveI : UniqueFactorizationMonoid R :=
    IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two R hdim
  rw [isRegularRing_iff]
  intro p _
  by_cases h : p = maximalIdeal R
  · subst h
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.atUnits R (maximalIdeal R).primeCompl
        (fun x ↦ by simp; exact fun a ↦ a)).toRingEquiv
  · have h1 : p.height + 1 ≤ (maximalIdeal R).height :=
      Ideal.height_add_one_le_of_lt_of_isPrime
        (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) h)
    have hm : (maximalIdeal R).height ≤ 1 + 1 := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hdim
      exact (WithBot.coe_le_coe.mp hdim).trans_eq one_add_one_eq_two.symm
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, ← Localization.AtPrime.map_eq_maximalIdeal]
    rcases Order.le_one_iff.mp ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (h1.trans hm)) with
      hp | hp
    · simp [Ideal.height_eq_zero_iff_eq_bot.mp hp]
    · obtain ⟨x, hx⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
      have hmap := congrArg (Ideal.map (algebraMap R (Localization.AtPrime p))) hx
      rw [Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton] at hmap
      rw [hp, hmap]
      exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite
        (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

end PowerSeriesDVRRegularAux

namespace PowerSeries

/-- Power series over a discrete valuation ring are regular local. This
does not need completeness of the coefficient ring. -/
public theorem isRegularLocalRing_of_isDiscreteValuationRing
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsRegularLocalRing (PowerSeries O) :=
  isRegularLocalRing_powerSeries O

/-- Power series over a discrete valuation ring are regular. This does
not need completeness of the coefficient ring or a characteristic
witness. -/
public theorem isRegularRing_of_isDiscreteValuationRing
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsRegularRing (PowerSeries O) := by
  haveI : IsRegularLocalRing (PowerSeries O) := isRegularLocalRing_powerSeries O
  apply PowerSeriesDVRRegularAux.isRegularRing_of_ringKrullDim_le_two
  rw [ringKrullDim_powerSeries, IsDiscreteValuationRing.ringKrullDim_eq_one]
  norm_num

/-- Power series over a complete discrete valuation ring form a regular
local ring of Krull dimension at most two, and hence a regular ring; the
coefficient map is local, and the stated properties of a natural number
carry over to the power series ring. -/
public theorem exists_isRegularLocalRing_isRegularRing_ringKrullDim_le_two_of_isDiscreteValuationRing
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    (p : ℕ) (hpO : ((p : ℕ) : O) ∈ maximalIdeal O) (hpO0 : ((p : ℕ) : O) ≠ 0) :
    ∃ (_ : IsRegularLocalRing (PowerSeries O)) (_ : IsRegularRing (PowerSeries O))
      (_ : IsAdicComplete (maximalIdeal (PowerSeries O)) (PowerSeries O))
      (_ : IsLocalHom (algebraMap O (PowerSeries O))),
      ringKrullDim (PowerSeries O) ≤ 2 ∧ ((p : ℕ) : PowerSeries O) ≠ 0 ∧
        ((p : ℕ) : PowerSeries O) ∈ maximalIdeal (PowerSeries O) := by
  haveI hreg : IsRegularLocalRing (PowerSeries O) :=
    isRegularLocalRing_of_isDiscreteValuationRing O
  have hdim : ringKrullDim (PowerSeries O) ≤ 2 := by
    rw [ringKrullDim_powerSeries, IsDiscreteValuationRing.ringKrullDim_eq_one]
    norm_num
  have hRR : IsRegularRing (PowerSeries O) := isRegularRing_of_isDiscreteValuationRing O
  have hcomplete : IsAdicComplete (maximalIdeal (PowerSeries O)) (PowerSeries O) :=
    MvPowerSeries.isAdicComplete_maximalIdeal
  have hloc : IsLocalHom (algebraMap O (PowerSeries O)) := by
    refine ⟨fun a ha => ?_⟩
    rw [← C_eq_algebraMap, isUnit_iff_constantCoeff, constantCoeff_C] at ha
    exact ha
  have hpC : ((p : ℕ) : PowerSeries O) = C ((p : ℕ) : O) :=
    (map_natCast (C (R := O)) p).symm
  have hp0 : ((p : ℕ) : PowerSeries O) ≠ 0 := by
    intro h
    apply hpO0
    have hcc := congrArg constantCoeff h
    rwa [hpC, constantCoeff_C, map_zero] at hcc
  have hpm : ((p : ℕ) : PowerSeries O) ∈ maximalIdeal (PowerSeries O) := by
    rw [hpC]
    exact PowerSeriesRegularAux.C_mem_maximalIdeal hpO
  exact ⟨hreg, hRR, hcomplete, hloc, hdim, hp0, hpm⟩

end PowerSeries
