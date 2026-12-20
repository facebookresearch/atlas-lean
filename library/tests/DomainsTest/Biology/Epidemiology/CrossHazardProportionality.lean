/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CrossHazardProportionality

/-!
# Tests for cross-hazard proportionality classes in age-period-cohort models

On the Lexis diagram with two age groups and two calendar periods, against a reference stratum
whose model has all parameters zero (so its hazard rate is `1`), five strata whose cross-hazard rate
ratios are in each of the five classes: `e^{p - a}` (PH-L only), `e^a` (PH-T only), `e^p` (PH-X
only), `e` (PH-A) and `e^{a + p}` (N-PH); `proportionality_classes` then puts each of them in no
other class. A pair with PH-A whose given models have different deviation terms, for which the
theorem gives a model of the first stratum with the deviation terms of the second and intercept
`1`. Two diagrams, with one period or with one age group, on which PH-L holds with PH-T, or with
PH-X, but PH-A fails: the hypotheses `A, P ≥ 2` of the theorem cannot be dropped.
-/

namespace DomainsTest.Biology.Epidemiology.CrossHazardProportionality

open Domains.Biology.Epidemiology.CrossHazardProportionality Set

-- The hazard rate `e^{μ + α(a) + π(p) + γ(p - a)}` of an age-period-cohort model.
noncomputable def apcHazard (m : APCModel) (a p : ℕ) : ℝ :=
  Real.exp (m.μ + m.α a + m.π p + m.γ ((p : ℤ) - a))

-- Each model is followed by its own hazard rate, on every diagram.
theorem followsAPCModel_apcHazard (A P : ℕ) (m : APCModel) :
    FollowsAPCModel A P (apcHazard m) m :=
  fun _ _ _ _ => ⟨Real.exp_pos _, Real.log_exp _⟩

-- The reference stratum: all parameters zero, so its hazard rate is `1`.
def reference : APCModel := ⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩

-- A stratum with cohort effect `γ(c) = c` and no other effect: log hazard rate `p - a`.
def cohortStratum : APCModel := ⟨0, fun _ => 0, fun _ => 0, fun c => c⟩

-- A stratum with age effect `α(a) = a` and no other effect: log hazard rate `a`.
def ageStratum : APCModel := ⟨0, fun a => a, fun _ => 0, fun _ => 0⟩

-- A stratum with period effect `π(p) = p` and no other effect: log hazard rate `p`.
def periodStratum : APCModel := ⟨0, fun _ => 0, fun p => p, fun _ => 0⟩

-- A stratum with intercept `1` and no effects: log hazard rate `1`.
def shiftedStratum : APCModel := ⟨1, fun _ => 0, fun _ => 0, fun _ => 0⟩

-- A stratum with age effect `a` and period effect `p`: log hazard rate `a + p`.
def agePeriodStratum : APCModel := ⟨0, fun a => a, fun p => p, fun _ => 0⟩

-- The cross-hazard rate ratio of a stratum against the reference stratum.
noncomputable def ratio (m : APCModel) : ℕ → ℕ → ℝ :=
  fun a p => apcHazard m a p / apcHazard reference a p

-- Against the reference stratum, the ratio is the stratum's own hazard rate.
theorem ratio_eq (m : APCModel) (a p : ℕ) :
    ratio m a p = Real.exp (m.μ + m.α a + m.π p + m.γ ((p : ℤ) - a)) := by
  simp [ratio, apcHazard, reference]

-- `1` is an age and a period of the diagram with two age groups and two periods.
theorem one_mem_Icc_two : (1 : ℕ) ∈ Icc 1 2 := ⟨le_rfl, by norm_num⟩

-- `2` is an age and a period of the diagram with two age groups and two periods.
theorem two_mem_Icc_two : (2 : ℕ) ∈ Icc 1 2 := ⟨by norm_num, le_rfl⟩

-- The cohort stratum's ratio `e^{p - a}` is PH-L only.
theorem phlOnly_cohortStratum : ProportionalityClass.phlOnly.Holds 2 2 (ratio cohortStratum) := by
  refine ⟨⟨fun c => Real.exp c, fun a _ p _ => ?_⟩, ?_, ?_⟩
  · simp [ratio_eq, cohortStratum]
  · rintro ⟨ψ, hψ⟩
    have h11 := hψ 1 one_mem_Icc_two 1 one_mem_Icc_two
    have h12 := hψ 1 one_mem_Icc_two 2 two_mem_Icc_two
    simp [ratio_eq, cohortStratum] at h11 h12
    linarith [Real.exp_lt_exp.2 (by norm_num : (0 : ℝ) < 1), Real.exp_zero]
  · rintro ⟨χ, hχ⟩
    have h12 := hχ 1 one_mem_Icc_two 2 two_mem_Icc_two
    have h22 := hχ 2 two_mem_Icc_two 2 two_mem_Icc_two
    simp [ratio_eq, cohortStratum] at h12 h22
    linarith [Real.exp_lt_exp.2 (by norm_num : (0 : ℝ) < 1), Real.exp_zero]

-- The age stratum's ratio `e^a` is PH-T only.
theorem phtOnly_ageStratum : ProportionalityClass.phtOnly.Holds 2 2 (ratio ageStratum) := by
  refine ⟨⟨fun a => Real.exp a, fun a _ p _ => ?_⟩, ?_, ?_⟩
  · simp [ratio_eq, ageStratum]
  · rintro ⟨φ, hφ⟩
    have h11 := hφ 1 one_mem_Icc_two 1 one_mem_Icc_two
    have h22 := hφ 2 two_mem_Icc_two 2 two_mem_Icc_two
    simp [ratio_eq, ageStratum] at h11 h22
    linarith [Real.exp_lt_exp.2 (by norm_num : (1 : ℝ) < 2)]
  · rintro ⟨χ, hχ⟩
    have h11 := hχ 1 one_mem_Icc_two 1 one_mem_Icc_two
    have h21 := hχ 2 two_mem_Icc_two 1 one_mem_Icc_two
    simp [ratio_eq, ageStratum] at h11 h21
    linarith [Real.exp_lt_exp.2 (by norm_num : (1 : ℝ) < 2)]

-- The period stratum's ratio `e^p` is PH-X only.
theorem phxOnly_periodStratum : ProportionalityClass.phxOnly.Holds 2 2 (ratio periodStratum) := by
  refine ⟨⟨fun p => Real.exp p, fun a _ p _ => ?_⟩, ?_, ?_⟩
  · simp [ratio_eq, periodStratum]
  · rintro ⟨φ, hφ⟩
    have h11 := hφ 1 one_mem_Icc_two 1 one_mem_Icc_two
    have h22 := hφ 2 two_mem_Icc_two 2 two_mem_Icc_two
    simp [ratio_eq, periodStratum] at h11 h22
    linarith [Real.exp_lt_exp.2 (by norm_num : (1 : ℝ) < 2)]
  · rintro ⟨ψ, hψ⟩
    have h11 := hψ 1 one_mem_Icc_two 1 one_mem_Icc_two
    have h12 := hψ 1 one_mem_Icc_two 2 two_mem_Icc_two
    simp [ratio_eq, periodStratum] at h11 h12
    linarith [Real.exp_lt_exp.2 (by norm_num : (1 : ℝ) < 2)]

-- The shifted stratum's ratio `e` is PH-A.
theorem pha_shiftedStratum : ProportionalityClass.pha.Holds 2 2 (ratio shiftedStratum) :=
  ⟨Real.exp 1, fun a _ p _ => by simp [ratio_eq, shiftedStratum]⟩

-- The age-period stratum's ratio `e^{a + p}` is N-PH.
theorem nph_agePeriodStratum : ProportionalityClass.nph.Holds 2 2 (ratio agePeriodStratum) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    have h11 := hφ 1 one_mem_Icc_two 1 one_mem_Icc_two
    have h22 := hφ 2 two_mem_Icc_two 2 two_mem_Icc_two
    simp [ratio_eq, agePeriodStratum] at h11 h22
    norm_num at h11 h22
    linarith [Real.exp_lt_exp.2 (by norm_num : (2 : ℝ) < 4)]
  · rintro ⟨ψ, hψ⟩
    have h11 := hψ 1 one_mem_Icc_two 1 one_mem_Icc_two
    have h12 := hψ 1 one_mem_Icc_two 2 two_mem_Icc_two
    simp [ratio_eq, agePeriodStratum] at h11 h12
    norm_num at h11 h12
    linarith [Real.exp_lt_exp.2 (by norm_num : (2 : ℝ) < 3)]
  · rintro ⟨χ, hχ⟩
    have h11 := hχ 1 one_mem_Icc_two 1 one_mem_Icc_two
    have h21 := hχ 2 two_mem_Icc_two 1 one_mem_Icc_two
    simp [ratio_eq, agePeriodStratum] at h11 h21
    norm_num at h11 h21
    linarith [Real.exp_lt_exp.2 (by norm_num : (2 : ℝ) < 3)]

/-- The five labels of `ProportionalityClass` are distinct. -/
example : [ProportionalityClass.phlOnly, .phtOnly, .phxOnly, .pha, .nph].Nodup := by decide

/-- `FollowsAPCModel` is satisfiable: the hazard rate of the cohort stratum follows its model on
the diagram with two age groups and two periods. -/
example : FollowsAPCModel 2 2 (apcHazard cohortStratum) cohortStratum :=
  followsAPCModel_apcHazard 2 2 cohortStratum

/-- A hazard rate that vanishes at a cell of the diagram follows no age-period-cohort model. -/
example (m : APCModel) : ¬FollowsAPCModel 1 1 (fun _ _ => 0) m :=
  fun h => lt_irrefl _ (h 1 ⟨le_rfl, le_rfl⟩ 1 ⟨le_rfl, le_rfl⟩).1

-- The theorem's partition clause for a stratum against the reference stratum, on the diagram
-- with two age groups and two periods.
theorem existsUnique_holds_ratio (m : APCModel) :
    ∃! c : ProportionalityClass, c.Holds 2 2 (ratio m) :=
  (proportionality_classes le_rfl le_rfl (followsAPCModel_apcHazard 2 2 m)
    (followsAPCModel_apcHazard 2 2 reference)).2.1

/-- PH-L only is not vacuous, and the theorem puts the cohort stratum's ratio `e^{p - a}` in no
other class. -/
example (c : ProportionalityClass) (hc : c.Holds 2 2 (ratio cohortStratum)) :
    c = .phlOnly :=
  (existsUnique_holds_ratio cohortStratum).unique hc phlOnly_cohortStratum

/-- PH-T only is not vacuous, and the theorem puts the age stratum's ratio `e^a` in no other
class. -/
example (c : ProportionalityClass) (hc : c.Holds 2 2 (ratio ageStratum)) : c = .phtOnly :=
  (existsUnique_holds_ratio ageStratum).unique hc phtOnly_ageStratum

/-- PH-X only is not vacuous, and the theorem puts the period stratum's ratio `e^p` in no other
class. -/
example (c : ProportionalityClass) (hc : c.Holds 2 2 (ratio periodStratum)) : c = .phxOnly :=
  (existsUnique_holds_ratio periodStratum).unique hc phxOnly_periodStratum

/-- PH-A is not vacuous, and the theorem puts the shifted stratum's ratio `e` in no other
class. -/
example (c : ProportionalityClass) (hc : c.Holds 2 2 (ratio shiftedStratum)) : c = .pha :=
  (existsUnique_holds_ratio shiftedStratum).unique hc pha_shiftedStratum

/-- N-PH is not vacuous, and the theorem puts the age-period stratum's ratio `e^{a + p}` in no
other class. -/
example (c : ProportionalityClass) (hc : c.Holds 2 2 (ratio agePeriodStratum)) : c = .nph :=
  (existsUnique_holds_ratio agePeriodStratum).unique hc nph_agePeriodStratum

/-- The cohort stratum's ratio is PH-L but not PH-A, as the theorem's characterization of PH-L
only says. -/
example : IsPHL 2 2 (ratio cohortStratum) ∧ ¬IsPHA 2 2 (ratio cohortStratum) :=
  ((proportionality_classes le_rfl le_rfl (followsAPCModel_apcHazard 2 2 cohortStratum)
    (followsAPCModel_apcHazard 2 2 reference)).2.2.1.1.1 phlOnly_cohortStratum)

-- A stratum with period effect `p` and cohort effect `1 - c`: its log hazard rate is `a + 1`,
-- although its age effect is `0`.
def tiltedStratum : APCModel := ⟨0, fun _ => 0, fun p => p, fun c => 1 - c⟩

-- Against the age stratum, whose log hazard rate is `a`, the tilted stratum's ratio is `e`.
theorem isPHA_tilted_age :
    IsPHA 2 2 (fun a p => apcHazard tiltedStratum a p / apcHazard ageStratum a p) := by
  refine ⟨Real.exp 1, fun a _ p _ => ?_⟩
  simp only [apcHazard, tiltedStratum, ageStratum]
  rw [div_eq_iff (Real.exp_pos _).ne', ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- The parametrization clause of the theorem is not vacuous: the tilted and age strata are PH-A
while their given models have different deviation terms, and the theorem gives a model of the
tilted stratum with the deviation terms of the age stratum, whose intercept is `1`, the logarithm
of their ratio `e`. -/
example : tiltedStratum.α ≠ ageStratum.α ∧
    ∃ m : APCModel, FollowsAPCModel 2 2 (apcHazard tiltedStratum) m ∧ m.α = ageStratum.α ∧
      m.π = ageStratum.π ∧ m.γ = ageStratum.γ ∧ m.μ = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun h 1
    simp [tiltedStratum, ageStratum] at this
  obtain ⟨⟨m, hm, hα, hπ, hγ, hRR⟩, -⟩ :=
    (proportionality_classes le_rfl le_rfl (followsAPCModel_apcHazard 2 2 tiltedStratum)
      (followsAPCModel_apcHazard 2 2 ageStratum)).2.2.2 isPHA_tilted_age
  refine ⟨m, hm, hα, hπ, hγ, ?_⟩
  have h := hRR 1 one_mem_Icc_two 1 one_mem_Icc_two
  simp only [apcHazard, tiltedStratum, ageStratum] at h
  have h1 : Real.exp (m.μ - 0) = Real.exp 1 := by
    rw [← h, div_eq_iff (Real.exp_pos _).ne', ← Real.exp_add]
    congr 1
    push_cast
    ring
  simpa using Real.exp_injective h1

/-- The hypothesis `P ≥ 2` cannot be dropped: on the diagram with two age groups and one period,
the age stratum's ratio `e^a` is PH-L and PH-T but not PH-A. -/
example : IsPHL 2 1 (ratio ageStratum) ∧ IsPHT 2 1 (ratio ageStratum) ∧
    ¬IsPHA 2 1 (ratio ageStratum) := by
  refine ⟨⟨fun c => Real.exp (1 - c), fun a _ p hp => ?_⟩,
    ⟨fun a => Real.exp a, fun a _ p _ => by simp [ratio_eq, ageStratum]⟩, ?_⟩
  · obtain rfl : p = 1 := le_antisymm hp.2 hp.1
    simp [ratio_eq, ageStratum]
  · rintro ⟨r, hr⟩
    have h11 := hr 1 ⟨le_rfl, by norm_num⟩ 1 ⟨le_rfl, le_rfl⟩
    have h21 := hr 2 ⟨by norm_num, le_rfl⟩ 1 ⟨le_rfl, le_rfl⟩
    simp [ratio_eq, ageStratum] at h11 h21
    linarith [Real.exp_lt_exp.2 (by norm_num : (1 : ℝ) < 2)]

/-- The hypothesis `A ≥ 2` cannot be dropped: on the diagram with one age group and two periods,
the period stratum's ratio `e^p` is PH-L and PH-X but not PH-A. -/
example : IsPHL 1 2 (ratio periodStratum) ∧ IsPHX 1 2 (ratio periodStratum) ∧
    ¬IsPHA 1 2 (ratio periodStratum) := by
  refine ⟨⟨fun c => Real.exp (c + 1), fun a ha p _ => ?_⟩,
    ⟨fun p => Real.exp p, fun a _ p _ => by simp [ratio_eq, periodStratum]⟩, ?_⟩
  · obtain rfl : a = 1 := le_antisymm ha.2 ha.1
    simp [ratio_eq, periodStratum]
  · rintro ⟨r, hr⟩
    have h11 := hr 1 ⟨le_rfl, le_rfl⟩ 1 ⟨le_rfl, by norm_num⟩
    have h12 := hr 1 ⟨le_rfl, le_rfl⟩ 2 ⟨by norm_num, le_rfl⟩
    simp [ratio_eq, periodStratum] at h11 h12
    linarith [Real.exp_lt_exp.2 (by norm_num : (1 : ℝ) < 2)]

end DomainsTest.Biology.Epidemiology.CrossHazardProportionality
