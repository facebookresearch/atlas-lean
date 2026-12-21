/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.InfectionAgeHIVEquilibrium
import Mathlib.Tactic.NormNum

/-!
# Numerical regressions for the infection-age HIV equilibrium

Two concrete admissible instances exercise both cases of the threshold: one with
`Q = 491 > 0`, where the positive equilibrium exists with `T̄ = 3 / 5`,
total load `491 / 365`, virus load `1964 / 1095` and an exponential age profile; one
with `Q = -91 / 100 < 0`, where no positive equilibrium exists. The positive instance
uses `σ = 2` and `c = 3`, so the expected values detect a missing `σ` or `c` factor.

The private instances and their admissibility proofs are
`DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium.paramsPos`,
`DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium.admPos`,
`DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium.paramsNeg`, and
`DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium.admNeg`.
The threshold computations are
`DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium.Q_pos491` and
`DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium.Q_neg`.

## Main results

The examples check existence and numerical values for the positive instance,
nonexistence for the negative instance, and existence with uniqueness on `[0, ∞)`.

Sources: X. Zhang, Z. Liu, "Bifurcation Analysis of an Age Structured HIV Infection Model
with Both Virus-to-Cell and Cell-to-Cell Transmissions", Int. J. Bifurcation Chaos 28
(2018), 1850109, https://doi.org/10.1142/s0218127418501092; arXiv:1711.02739, Section 1
(model and Assumption 1.1), Section 2.1 (rescaling) and Section 2.2 (existence of
equilibria), https://doi.org/10.48550/arXiv.1711.02739.
-/

namespace DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium

open WantedExt.Biology.InfectionAgeHIVEquilibriumWanted
open Params

/-- `DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium.paramsPos`:
admissible parameters with `Q = 491 > 0`. -/
private noncomputable def paramsPos : Params :=
  { source := 2, deathU := 1, prolif := 1, capacity := 10, betaV := 1, betaC := 1,
    deathI := 2, burst := 2, clear := 3, eclipse := 1,
    betaStar := 2 * Real.exp (2 * 1) }

private theorem admPos : paramsPos.Admissible :=
  { source_pos := by norm_num [paramsPos]
    deathU_pos := by norm_num [paramsPos]
    prolif_pos := by norm_num [paramsPos]
    capacity_pos := by norm_num [paramsPos]
    betaV_pos := by norm_num [paramsPos]
    betaC_pos := by norm_num [paramsPos]
    deathI_pos := by norm_num [paramsPos]
    burst_pos := by norm_num [paramsPos]
    clear_pos := by norm_num [paramsPos]
    eclipse_pos := by norm_num [paramsPos]
    betaStar_eq := by simp [paramsPos] }

/-- `DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium.paramsNeg`:
admissible parameters with `Q = -91 / 100 < 0`. -/
private noncomputable def paramsNeg : Params :=
  { source := 1, deathU := 1, prolif := 1, capacity := 1, betaV := 1 / 10,
    betaC := 1 / 10, deathI := 1, burst := 2, clear := 1, eclipse := 1,
    betaStar := 1 * Real.exp (1 * 1) }

private theorem admNeg : paramsNeg.Admissible :=
  { source_pos := by norm_num [paramsNeg]
    deathU_pos := by norm_num [paramsNeg]
    prolif_pos := by norm_num [paramsNeg]
    capacity_pos := by norm_num [paramsNeg]
    betaV_pos := by norm_num [paramsNeg]
    betaC_pos := by norm_num [paramsNeg]
    deathI_pos := by norm_num [paramsNeg]
    burst_pos := by norm_num [paramsNeg]
    clear_pos := by norm_num [paramsNeg]
    eclipse_pos := by norm_num [paramsNeg]
    betaStar_eq := by simp [paramsNeg] }

private theorem Q_pos491 : Q paramsPos = 491 := by
  simp only [Q, P, paramsPos]
  norm_num

private theorem Q_neg : Q paramsNeg = -91 / 100 := by
  simp only [Q, P, paramsNeg]
  norm_num

/-- With `Q = 491 > 0`, the positive equilibrium exists and takes the stated
numerical values. -/
example : ∃ T V i, IsPositiveEquilibrium paramsPos T V i ∧ T = 3 / 5 ∧
    totalLoad i = 491 / 365 ∧ V = 1964 / 1095 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ a, 0 ≤ a → i a = C * Real.exp (-2 * a) := by
  obtain ⟨T, V, i, h⟩ :=
    (exists_unique_positive_equilibrium_iff_Q_pos paramsPos admPos).1.mpr
      (by rw [Q_pos491]; norm_num)
  obtain ⟨hT, hL, hV, C, hCpos, hCform⟩ :=
    (exists_unique_positive_equilibrium_iff_Q_pos paramsPos admPos).2.1 T V i h
  refine ⟨T, V, i, h, ?_, ?_, ?_, C, hCpos, ?_⟩
  · rw [hT]
    simp only [P, paramsPos]
    norm_num
  · rw [hL]
    simp only [Q, P, paramsPos]
    norm_num
  · rw [hV, hL]
    simp only [Q, P, paramsPos]
    norm_num
  · intro a ha
    have hCf := hCform a ha
    simpa [paramsPos] using hCf

/-- With `Q = -91 / 100 < 0`, no positive equilibrium exists. -/
example : ¬ ∃ T V i, IsPositiveEquilibrium paramsNeg T V i := by
  intro h
  have hpos := (exists_unique_positive_equilibrium_iff_Q_pos paramsNeg admNeg).1.mp h
  rw [Q_neg] at hpos
  norm_num at hpos

/-- For the positive-threshold instance, an equilibrium exists and every positive
equilibrium agrees with it on the physical age domain. -/
example : ∃ T V i, IsPositiveEquilibrium paramsPos T V i ∧
    ∀ T' V' i', IsPositiveEquilibrium paramsPos T' V' i' →
      T' = T ∧ V' = V ∧ Set.EqOn i' i (Set.Ici 0) := by
  have h := exists_unique_positive_equilibrium_iff_Q_pos paramsPos admPos
  obtain ⟨T, V, i, hi⟩ := h.1.mpr (by rw [Q_pos491]; norm_num)
  exact ⟨T, V, i, hi, fun T' V' i' hi' => h.2.2 T' V' i' T V i hi' hi⟩

end DomainsTest.Biology.Epidemiology.InfectionAgeHIVEquilibrium
