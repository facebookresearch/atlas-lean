/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.InteractionRatesReplicator
import Domains.Biology.Epidemiology.SIS
import Mathlib.Tactic.FinCases

/-!
# Tests for interaction-rate replicator dynamics

Mixed two-strategy count derivatives and explicit positive-size trajectories exercise
positive, negative and zero density nullclines.

Source: K. Argasinski and M. Broom, "Interaction rates, vital rates, background fitness
and replicator dynamics: how to embed evolutionary game structure into realistic
population dynamics", Theory in Biosciences 137 (2018), 33–50, The general model,
Eqs. (1)–(8), https://doi.org/10.1007/s12064-017-0257-y.
-/

@[expose] public section

namespace DomainsTest.Biology.InteractionRatesReplicator

open Filter Topology
open WantedExt.Biology.InteractionRatesReplicatorWanted
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex replicatorField)
open MathlibExt.Biology.Epidemiology.SIS

private noncomputable def survival : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  fun _ i => if i = 0 then 1 / 2 else 3 / 4

private def offspring : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i _ => if i = 0 then 4 else 2

example (N : ℝ → Fin 2 → ℝ)
    (hnonneg : ∀ t, 0 ≤ t → ∀ i, 0 ≤ N t i)
    (hinit : ∀ i, N 0 i = 1)
    (hcounts : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun u => N u i)
      (N t i * ((2 * focalFertility survival offspring
        (fun j => N t j / ∑ k, N t k) i + 2 * 1) * (1 - (∑ k, N t k) / 8) +
        2 * (survival (fun j => N t j / ∑ k, N t k) i - 1) - 2 * (1 / 4))) t) :
    HasDerivAt (fun t => N (t / 2) 0 / (N (t / 2) 0 + N (t / 2) 1)) (1 / 32) 0 ∧
    HasDerivAt (fun t => N (t / 2) 1 / (N (t / 2) 0 + N (t / 2) 1)) (-(1 / 32)) 0 ∧
    HasDerivAt (fun t => N (t / 2) 0 + N (t / 2) 1) (23 / 8) 0 := by
  have h := (interaction_rates_replicator_and_density_attraction survival offspring
    (by intro q hq i; fin_cases i <;> norm_num [survival])
    (by intro i j; fin_cases i <;> norm_num [offspring])
    2 2 1 (1 / 4) 8 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 N hnonneg hcounts 0 (by norm_num)
    (by simp [hinit])
  have h0 := (h.2.1 0).1
  have h1 := (h.2.1 1).1
  have hn := h.2.2
  norm_num [hinit, Fin.sum_univ_two, survival, offspring, focalFertility,
    replicatorField, Matrix.mulVec, dotProduct, Matrix.replicateCol_apply] at h0 h1 hn
  exact ⟨h0, h1, hn⟩

private noncomputable def mixed : Fin 2 → ℝ := fun i => if i = 0 then 1 / 3 else 2 / 3

private noncomputable def uniformSurvival : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ => 1 / 2

private theorem density_test (β : ℝ) (hβ : 0 < β) :
    (3 / 2 < β → Tendsto (sisInfected β (3 / 2) 8 3) atTop
      (𝓝 ((1 - (3 / 2) / β) * 8))) ∧
    (β ≤ 3 / 2 → Tendsto (sisInfected β (3 / 2) 8 3) atTop (𝓝 0)) := by
  have hq : mixed ∈ simplex (Fin 2) := by
    constructor
    · intro i; fin_cases i <;> norm_num [mixed]
    · norm_num [mixed, Fin.sum_univ_two]
  have hV (i : Fin 2) : focalFertility uniformSurvival (fun _ _ => 2 * β) mixed i = β := by
    simp only [focalFertility, uniformSurvival, Fin.sum_univ_two, mixed]
    norm_num
    ring
  have hsumV : ∑ i, mixed i * focalFertility uniformSurvival (fun _ _ => 2 * β) mixed i = β := by
    simp only [hV, Fin.sum_univ_two, mixed]
    norm_num
    ring
  have hsumS : ∑ i, mixed i * uniformSurvival mixed i = 1 / 2 := by
    norm_num [mixed, uniformSurvival, Fin.sum_univ_two]
  have h := (interaction_rates_replicator_and_density_attraction uniformSurvival
    (fun _ _ => 2 * β) (by intro q hq i; norm_num [uniformSurvival])
    (by intro i j; positivity) 2 2 0 1 8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2 mixed hq
    (by simpa only [mul_zero, zero_add, hsumV] using hβ)
  dsimp only at h
  norm_num [hsumV, hsumS] at h
  have hsol := isSolution_sis (γ := (3 / 2 : ℝ)) hβ.le (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) ≤ 3)
  have hlimit := h.2 (sisInfected β (3 / 2) 8 3) (by simp) (fun t ht => by
    convert hsol.hasDerivAt_infected t ht using 1
    dsimp only [sisSusceptible]
    ring)
  constructor
  · intro hsuper
    apply hlimit.1
    exact (div_lt_one hβ).mpr hsuper
  · intro hsub
    apply hlimit.2
    have : 1 ≤ (3 / 2) / β := (le_div_iff₀ hβ).mpr (by simpa using hsub)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

example : sisInfected 3 (3 / 2) 8 3 0 = 3 ∧
    Tendsto (sisInfected 3 (3 / 2) 8 3) atTop (𝓝 4) := by
  refine ⟨by simp, ?_⟩
  convert (density_test 3 (by norm_num)).1 (by norm_num) using 1
  norm_num

example : (1 - (3 / 2) / (1 : ℝ)) * 8 = -4 ∧
    sisInfected 1 (3 / 2) 8 3 0 = 3 ∧
    Tendsto (sisInfected 1 (3 / 2) 8 3) atTop (𝓝 0) := by
  exact ⟨by norm_num, by simp, (density_test 1 (by norm_num)).2 (by norm_num)⟩

example : (1 - (3 / 2) / (3 / 2 : ℝ)) * 8 = 0 ∧
    sisInfected (3 / 2) (3 / 2) 8 3 0 = 3 ∧
    Tendsto (sisInfected (3 / 2) (3 / 2) 8 3) atTop (𝓝 0) := by
  exact ⟨by norm_num, by simp, (density_test (3 / 2) (by norm_num)).2 le_rfl⟩

end DomainsTest.Biology.InteractionRatesReplicator
