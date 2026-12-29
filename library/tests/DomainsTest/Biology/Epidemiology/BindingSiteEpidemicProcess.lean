/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.BindingSiteEpidemicProcess
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for the finite-population epidemic on a monogamous partnership network

Concrete rates `ρ = 2`, `σ = 1`, `μ = 1/10`, `β = 1`, for which `p_in = 1/2`, and the expected
population size `N = 100`: event rates at concrete states, the state after each kind of event,
the change in the population size that each event makes, the seeding of the infection, the
fraction of free binding sites, and the trivial value `0` of the probability that fewer than `0`
free binding sites are ever created.
-/

open MeasureTheory

namespace DomainsTest.Biology.Epidemiology.BindingSiteEpidemicProcess

open Domains.Biology.Epidemiology.BindingSiteBranchingProcess
open Domains.Biology.Epidemiology.BindingSiteEpidemicProcess

/-- The rates `ρ = 2`, `σ = 1`, `μ = 1/10`, `β = 1`. -/
noncomputable def example_rates : Parameters :=
  ⟨2, 1, 1 / 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem example_pIn : example_rates.pIn = 1 / 2 := by
  have h : √((1 : ℝ) ^ 2 + 4 * 2 * 1) = 3 := by
    rw [show ((1 : ℝ) ^ 2 + 4 * 2 * 1) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [Parameters.pIn, example_rates, freeSiteFractionRoot, h]
  norm_num

/-- A state with `3` susceptible and `1` infected individuals without a partner, `2`
susceptible partnerships, `3` mixed partnerships, `1` infected partnership, and `5` free binding
sites of infected individuals created so far. -/
def example_state : State := ⟨3, 1, 2, 3, 1, 5⟩

/-! ### Event rates -/

-- Entrants arrive at rate `μ N = 10`, half of them alone.
theorem rate_entrantAlone : example_rates.eventRate 100 .entrantAlone example_state = 5 := by
  simp only [Parameters.eventRate, example_state, example_pIn]
  norm_num [example_rates]

-- Pairing with a susceptible at `μ N p_in · 3/4`, with an infected at `μ N p_in · 1/4`.
theorem rate_entrantPairsSusceptible :
    example_rates.eventRate 100 .entrantPairsSusceptible example_state = 15 / 4 := by
  simp only [Parameters.eventRate, example_state, example_pIn]
  norm_num [example_rates]

theorem rate_entrantPairsInfected :
    example_rates.eventRate 100 .entrantPairsInfected example_state = 5 / 4 := by
  simp only [Parameters.eventRate, example_state, example_pIn]
  norm_num [example_rates]

-- An entrant pairs only with someone without a partner: no one is without a partner here, so it
-- stays alone at the full rate `μ N = 10`.
theorem rate_entrantAlone_no_singles :
    example_rates.eventRate 100 .entrantAlone ⟨0, 0, 2, 3, 1, 5⟩ = 10 := by
  simp only [Parameters.eventRate, example_pIn]
  norm_num [example_rates]

theorem rate_entrantPairs_no_singles :
    example_rates.eventRate 100 .entrantPairsSusceptible ⟨0, 0, 2, 3, 1, 5⟩ = 0 := by
  simp [Parameters.eventRate]

-- Leaving: each individual at rate `μ`; a partnership of two susceptibles loses a member at `2 μ`.
theorem rate_leaveFromSusceptiblePair :
    example_rates.eventRate 100 .leaveFromSusceptiblePair example_state = 2 / 5 := by
  simp only [Parameters.eventRate, example_state, example_rates]
  norm_num

-- Separation and transmission.
theorem rate_separateMixedPair :
    example_rates.eventRate 100 .separateMixedPair example_state = 3 := by
  simp only [Parameters.eventRate, example_state, example_rates]
  norm_num

theorem rate_transmit : example_rates.eventRate 100 .transmit example_state = 3 := by
  simp only [Parameters.eventRate, example_state, example_rates]
  norm_num

-- Pairing at rate `ρ / N` per pair: `3 · 2 / 2 = 3` susceptible pairs, `3` mixed pairs of
-- individuals, no infected pair of individuals (one infected individual).
theorem rate_pairSusceptibles :
    example_rates.eventRate 100 .pairSusceptibles example_state = 3 / 50 := by
  simp only [Parameters.eventRate, example_state, example_rates]
  norm_num

theorem rate_pairSusceptibleInfected :
    example_rates.eventRate 100 .pairSusceptibleInfected example_state = 3 / 50 := by
  simp only [Parameters.eventRate, example_state, example_rates]
  norm_num

theorem rate_pairInfecteds : example_rates.eventRate 100 .pairInfecteds example_state = 0 := by
  simp only [Parameters.eventRate, example_state, example_rates]
  norm_num

/-! ### States after events -/

theorem succ_transmit :
    eventSucc .transmit example_state = ⟨3, 1, 2, 2, 2, 5⟩ := rfl

theorem succ_separateMixedPair :
    eventSucc .separateMixedPair example_state = ⟨4, 2, 2, 2, 1, 6⟩ := rfl

theorem succ_leaveSusceptibleOfMixedPair :
    eventSucc .leaveSusceptibleOfMixedPair example_state = ⟨3, 2, 2, 2, 1, 6⟩ := rfl

theorem succ_leaveFromInfectedPair :
    eventSucc .leaveFromInfectedPair example_state = ⟨3, 2, 2, 3, 0, 6⟩ := rfl

theorem succ_separateInfectedPair :
    eventSucc .separateInfectedPair example_state = ⟨3, 3, 2, 3, 0, 7⟩ := rfl

theorem succ_pairSusceptibleInfected :
    eventSucc .pairSusceptibleInfected example_state = ⟨2, 0, 2, 4, 1, 5⟩ := rfl

theorem succ_leaveInfectedOfMixedPair :
    eventSucc .leaveInfectedOfMixedPair example_state = ⟨4, 1, 2, 2, 1, 5⟩ := rfl

-- Counts stay at `0` instead of going negative.
theorem succ_leaveSusceptibleAlone_zero :
    eventSucc .leaveSusceptibleAlone ⟨0, 1, 0, 0, 0, 1⟩ = ⟨0, 1, 0, 0, 0, 1⟩ := rfl

/-! ### Population size

Entrants add one individual, departures remove one, and pairing, separation and transmission
keep the population size. -/

theorem population_entrants (x : State) (hs : 0 < x.s) (hi : 0 < x.i) :
    (eventSucc .entrantAlone x).population = x.population + 1 ∧
    (eventSucc .entrantPairsSusceptible x).population = x.population + 1 ∧
    (eventSucc .entrantPairsInfected x).population = x.population + 1 := by
  simp only [eventSucc, State.population]
  omega

theorem population_leave (x : State) (hs : 0 < x.s) (hi : 0 < x.i) (hss : 0 < x.ss)
    (hsi : 0 < x.si) (hii : 0 < x.ii) :
    (eventSucc .leaveSusceptibleAlone x).population + 1 = x.population ∧
    (eventSucc .leaveInfectedAlone x).population + 1 = x.population ∧
    (eventSucc .leaveFromSusceptiblePair x).population + 1 = x.population ∧
    (eventSucc .leaveSusceptibleOfMixedPair x).population + 1 = x.population ∧
    (eventSucc .leaveInfectedOfMixedPair x).population + 1 = x.population ∧
    (eventSucc .leaveFromInfectedPair x).population + 1 = x.population := by
  simp only [eventSucc, State.population]
  omega

theorem population_internal (x : State) (hs : 2 ≤ x.s) (hi : 2 ≤ x.i) (hss : 0 < x.ss)
    (hsi : 0 < x.si) (hii : 0 < x.ii) :
    (eventSucc .separateSusceptiblePair x).population = x.population ∧
    (eventSucc .separateMixedPair x).population = x.population ∧
    (eventSucc .separateInfectedPair x).population = x.population ∧
    (eventSucc .pairSusceptibles x).population = x.population ∧
    (eventSucc .pairSusceptibleInfected x).population = x.population ∧
    (eventSucc .pairInfecteds x).population = x.population ∧
    (eventSucc .transmit x).population = x.population := by
  simp only [eventSucc, State.population]
  omega

/-! ### Seeding and the free-site fraction -/

theorem seedInfection_example : seedInfection ⟨5, 0, 2, 0, 0, 0⟩ = ⟨4, 1, 2, 0, 0, 1⟩ := by
  simp [seedInfection]

-- With no individual without a partner, nothing changes.
theorem seedInfection_no_singles : seedInfection ⟨0, 0, 2, 0, 0, 0⟩ = ⟨0, 0, 2, 0, 0, 0⟩ := by
  simp [seedInfection]

-- With only infected individuals without a partner, nothing changes either.
theorem seedInfection_no_susceptible_singles :
    seedInfection ⟨0, 2, 2, 0, 0, 3⟩ = ⟨0, 2, 2, 0, 0, 3⟩ := by
  simp [seedInfection]

-- `3 + 1` free sites among `3 + 1 + 2 (2 + 3 + 1) = 16` binding sites.
theorem freeSiteFraction_example : example_state.freeSiteFraction = 1 / 4 := by
  simp only [State.freeSiteFraction, example_state]
  norm_num

theorem population_example : example_state.population = 16 := rfl

theorem freeSiteFraction_empty : (⟨0, 0, 0, 0, 0, 0⟩ : State).freeSiteFraction = 0 := by
  simp [State.freeSiteFraction]

/-! ### The probability of fewer than `K` created free binding sites -/

-- With `K = 0` no state has fewer than `0` created free sites, so the probability is `0`.
theorem probFewerThanFreeSites_zero (N : ℕ) (π : PMF State) :
    example_rates.probFewerThanFreeSites N π 0 = 0 := by
  simp [Parameters.probFewerThanFreeSites]

end DomainsTest.Biology.Epidemiology.BindingSiteEpidemicProcess
