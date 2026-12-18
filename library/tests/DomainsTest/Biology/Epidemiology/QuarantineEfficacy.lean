/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.QuarantineEfficacy

/-!
# Tests for quarantine efficacy as a phase-type escape probability

Witnesses for `quarantine_efficacy_poisson_releases` with the rates `ε₁ = ε₂ = γ = 1`, the
probabilities `p = δ = 1/2` and the initial distribution `C₀ = (1/4, 1/4, 0, 0, 1/4, 1/4, 0, 0, 0)`,
a quarter of the mass in each unobserved infected state: its hypotheses hold; with `β = S₀ = 1`
and `η = ξ = 1/2` the reproduction number is `1/2 + 1/2 + 1 = 2`; and the efficacy starts at `0`,
lies in `[0, 1]` and tends to `1`.
-/

namespace DomainsTest.Biology.Epidemiology.QuarantineEfficacy

open WantedExt.Biology.QuarantineEfficacyWanted Filter Topology Matrix
open scoped NNReal

/-- The initial distribution `(1/4, 1/4, 0, 0, 1/4, 1/4, 0, 0, 0)`: a quarter of the mass in each
unobserved infected state. -/
noncomputable def uniformUnobserved : Fin 9 → ℝ := ![1 / 4, 1 / 4, 0, 0, 1 / 4, 1 / 4, 0, 0, 0]

lemma uniformUnobserved_nonneg (j : Fin 9) : 0 ≤ uniformUnobserved j := by
  fin_cases j <;> norm_num [uniformUnobserved]

lemma uniformUnobserved_sum : ∑ j, uniformUnobserved j = 1 := by
  simp [uniformUnobserved, Fin.sum_univ_succ]
  norm_num

lemma uniformUnobserved_support (j : Fin 9) (hj : j ∉ unobserved) : uniformUnobserved j = 0 := by
  fin_cases j <;> simp_all [uniformUnobserved, unobserved]

lemma half_mem_Icc : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩

/-- The reproduction number of the witness is `2`. -/
example :
    1 * ((infectionWeights (1 / 2) (1 / 2) ᵥ* (nextGenV 1 1 1 (1 / 2) (1 / 2))⁻¹) ⬝ᵥ
      initialInfected) * 1 = (2 : ℝ) := by
  have h := quarantine_efficacy_poisson_releases.{0} 1 1 1 (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) 1
    uniformUnobserved one_pos one_pos one_pos half_mem_Icc half_mem_Icc uniformUnobserved_nonneg
    uniformUnobserved_sum uniformUnobserved_support
  rw [h.1]
  norm_num

/-- The efficacy of the witness starts at `0`. -/
example : quarantineEfficacy (stageGenerator 1 1 1 (1 / 2) (1 / 2)) uniformUnobserved 0 = 0 :=
  (quarantine_efficacy_poisson_releases.{0} 1 1 1 (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) 1
    uniformUnobserved one_pos one_pos one_pos half_mem_Icc half_mem_Icc uniformUnobserved_nonneg
    uniformUnobserved_sum uniformUnobserved_support).2.2.2.1

/-- The efficacy of the witness lies in `[0, 1]` after a quarantine of length `7`. -/
example :
    quarantineEfficacy (stageGenerator 1 1 1 (1 / 2) (1 / 2)) uniformUnobserved (7 : ℝ≥0) ∈
      Set.Icc 0 1 :=
  (quarantine_efficacy_poisson_releases.{0} 1 1 1 (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) 1
    uniformUnobserved one_pos one_pos one_pos half_mem_Icc half_mem_Icc uniformUnobserved_nonneg
    uniformUnobserved_sum uniformUnobserved_support).2.1 7

/-- The efficacy of the witness tends to `1`. -/
example :
    Tendsto (fun t : ℝ≥0 => quarantineEfficacy (stageGenerator 1 1 1 (1 / 2) (1 / 2))
      uniformUnobserved t) atTop (𝓝 1) :=
  (quarantine_efficacy_poisson_releases.{0} 1 1 1 (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) 1
    uniformUnobserved one_pos one_pos one_pos half_mem_Icc half_mem_Icc uniformUnobserved_nonneg
    uniformUnobserved_sum uniformUnobserved_support).2.2.2.2.1

end DomainsTest.Biology.Epidemiology.QuarantineEfficacy
