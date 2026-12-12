/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS

/-!
# Tests for the heterogeneous mean-field SIS model

Witnesses for the definitions of `Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS`. The rates
and laws are those of the model for `α > 0` and susceptibilities in `[0, 1]`, with its independent
clocks and marks; where a test has no such hypothesis it computes matrix entries only.

* For one agent with susceptibility `θ`, the chain on `{susceptible, infected}` infects at rate
  `α` and recovers at rate `1`, and for `α > 0` the equilibrium occupancy of the quenched model with
  `θ = 0` is `α / (1 + α)`.
* The infected fraction of a configuration of two agents with one infected agent is `1 / 2`, and
  an infected agent recovers at rate `1` while a susceptible one is infected at rate
  `α + θ / 2`.
-/

open Finset Matrix

namespace DomainsTest.Biology.Epidemiology.HeterogeneousMeanFieldSIS

open Domains.Biology.Epidemiology.HeterogeneousMeanFieldSIS

/-- The configuration of `M` agents, all susceptible. -/
abbrev allSusceptible (M : ℕ) : Config M := fun _ => false

/-- The configuration of `M` agents, all infected. -/
abbrev allInfected (M : ℕ) : Config M := fun _ => true

example : infectedFraction (allSusceptible 1) = 0 := by
  simp [infectedFraction, infectedCount]

example : infectedFraction (allInfected 1) = 1 := by
  simp [infectedFraction, infectedCount]

/-- Two agents, the first infected. -/
def firstInfected : Config 2 := fun m => decide (m = 0)

theorem infectedCount_firstInfected : infectedCount firstInfected = 1 := by decide

example : infectedFraction firstInfected = 1 / 2 := by
  simp [infectedFraction, infectedCount_firstInfected]

example (α : ℝ) (θ : Fin 1 → ℝ) : flipRate α θ (allSusceptible 1) 0 = α := by
  simp [flipRate, infectedFraction, infectedCount]

example (α : ℝ) (θ : Fin 1 → ℝ) : flipRate α θ (allInfected 1) 0 = 1 := by
  simp [flipRate]

example (α θ : ℝ) : flipRate α (fun _ : Fin 2 => θ) firstInfected 1 = α + θ / 2 := by
  have h : infectedFraction firstInfected = 1 / 2 := by
    simp [infectedFraction, infectedCount_firstInfected]
  simp [flipRate, firstInfected, h]
  ring

theorem allInfected_eq_update : allInfected 1 = Function.update (allSusceptible 1) 0 true := by
  funext i
  fin_cases i
  simp

theorem allSusceptible_eq_update : allSusceptible 1 = Function.update (allInfected 1) 0 false := by
  funext i
  fin_cases i
  simp

/-- For one agent, the entry of the generator from susceptible to infected is `α`: the infection
rate when `α > 0`. -/
theorem generator_one_susceptible_infected (α θ : ℝ) :
    generator α (fun _ : Fin 1 => θ) (allSusceptible 1) (allInfected 1) = α := by
  simp [generator, flipRate, infectedFraction, infectedCount, allSusceptible,
    allInfected_eq_update]

/-- For one agent, the entry of the generator from infected to susceptible is `1`, the recovery
rate. -/
theorem generator_one_infected_susceptible (α θ : ℝ) :
    generator α (fun _ : Fin 1 => θ) (allInfected 1) (allSusceptible 1) = 1 := by
  simp [generator, flipRate, allInfected, allSusceptible_eq_update]

theorem generator_one_susceptible_susceptible (α θ : ℝ) :
    generator α (fun _ : Fin 1 => θ) (allSusceptible 1) (allSusceptible 1) = -α := by
  simp [generator, flipRate, infectedFraction, infectedCount, allSusceptible]

theorem generator_one_infected_infected (α θ : ℝ) :
    generator α (fun _ : Fin 1 => θ) (allInfected 1) (allInfected 1) = -1 := by
  simp [generator, flipRate, allInfected]

/-- For one agent and `α > 0`, the probability vector `(1, α) / (1 + α)` is stationary. The value of
`θ` plays no part, since a single susceptible agent has no infected contact. -/
example {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    let π : Config 1 → ℝ := fun s => if s 0 = true then α / (1 + α) else 1 / (1 + α)
    (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 ∧ π ᵥ* generator α (fun _ : Fin 1 => θ) = 0 := by
  intro π
  have hα1 : (1 + α) ≠ 0 := by positivity
  have hsum : ∀ f : Config 1 → ℝ, ∑ s, f s = f (allSusceptible 1) + f (allInfected 1) := by
    intro f
    have e0 : (Equiv.funUnique (Fin 1) Bool).symm false = allSusceptible 1 := by
      funext i
      fin_cases i
      rfl
    have e1 : (Equiv.funUnique (Fin 1) Bool).symm true = allInfected 1 := by
      funext i
      fin_cases i
      rfl
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, e0, e1, add_comm]
  refine ⟨fun s => by simp only [π]; split_ifs <;> positivity, ?_, ?_⟩
  · rw [hsum]
    simp [π, allSusceptible, allInfected]
    field_simp
  · funext s'
    simp only [Matrix.vecMul, dotProduct, hsum]
    rcases Bool.eq_false_or_eq_true (s' 0) with h | h
    · have hs' : s' = allInfected 1 := by
        funext i
        fin_cases i
        simpa [allInfected] using h
      subst hs'
      simp [π, allInfected, generator_one_susceptible_infected,
        generator_one_infected_infected]
      field_simp
      ring
    · have hs' : s' = allSusceptible 1 := by
        funext i
        fin_cases i
        simpa [allSusceptible] using h
      subst hs'
      simp [π, allSusceptible, allInfected, generator_one_susceptible_susceptible,
        generator_one_infected_susceptible]
      field_simp
      ring

/-- For `α > 0` and `θ_m ≥ 0`, the vector `w_m = (α + θ_m x) / (1 + α + θ_m x)` is a zero of the
quenched system for a fixed point `x` of `IsQuenchedEquilibrium`. -/
example {M : ℕ} {α : ℝ} (hα : 0 < α) {θ : Fin M → ℝ} (hθ : ∀ m, 0 ≤ θ m) {x : ℝ}
    (hx : IsQuenchedEquilibrium α θ x) (m : Fin M) :
    quenchedField α θ (fun k => (α + θ k * x) / (1 + α + θ k * x)) m = 0 := by
  have hx0 : 0 ≤ x := hx.1.1
  have hpos : ∀ k, 0 < 1 + α + θ k * x := fun k => by
    have := mul_nonneg (hθ k) hx0
    linarith
  have hmean : (∑ k, (α + θ k * x) / (1 + α + θ k * x)) / M = x := hx.2.symm
  unfold quenchedField
  rw [hmean]
  have := hpos m
  field_simp
  ring

/-- For `α > 0`, `α / (1 + α)` is an equilibrium occupancy of the quenched model with `θ = 0` and
one agent. -/
example {α : ℝ} (hα : 0 < α) :
    IsQuenchedEquilibrium α (fun _ : Fin 1 => 0) (α / (1 + α)) := by
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by linarith)]
    linarith
  · simp

end DomainsTest.Biology.Epidemiology.HeterogeneousMeanFieldSIS
