/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.StressStructuredSIR

/-! # Tests for the stress-structured SIR model -/

-- With `Λ = α = μ = 1` and no recovery or disease death, `S_N⁰ = S_S⁰ = 1 / 2` and
-- `ν_N = ν_S = 1`, so `R₀ = (β_N + β_S) / 2`: `β_N = β_S = 2` gives `R₀ = 2` (one endemic
-- equilibrium, extinction probabilities in `(0, 1)`), and `β_N = β_S = 1 / 2` gives `R₀ = 1 / 2`
-- (no endemic equilibrium, certain extinction).

namespace DomainsTest.Biology.Epidemiology.StressStructuredSIR

open Domains.Biology.Epidemiology.StressStructuredSIR
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open MathlibExt.Probability.MultitypeGaltonWatson (extinctionProb)
open MeasureTheory

/-- The disease-free equilibrium is `(1 / 2, 1 / 2, 0, 0, 0)`. -/
example (x : Fin 5 → ℝ) :
    (field 1 1 1 2 2 0 0 0 0 x = 0 ∧ x 2 = 0 ∧ x 3 = 0) ↔ x = ![1 / 2, 1 / 2, 0, 0, 0] := by
  rw [diseaseFree_equilibrium_iff one_pos zero_le_one x]
  norm_num

/-- The next-generation matrix gives `R₀ = 2`. -/
example : R0 !![1, 1; 1, 1] !![1, 0; 0, 1] = 2 := by
  have h := (nextGeneration_R0_eq (Λ := 1) (α := 1) (μ := 1) (βN := 2) (βS := 2) (γN := 0)
    (γS := 0) (dN := 0) (dS := 0) zero_le_one one_pos zero_le_one zero_le_two zero_le_two le_rfl
    le_rfl le_rfl le_rfl).2
  norm_num at h
  exact h

/-- With `R₀ = 2` there is exactly one endemic equilibrium. -/
example : ∃! x : Fin 5 → ℝ,
    (∀ j, 0 ≤ x j) ∧ field 1 1 1 2 2 0 0 0 0 x = 0 ∧ 0 < x 2 + x 3 :=
  (endemic_equilibrium_threshold one_pos one_pos zero_le_one two_pos zero_le_two le_rfl le_rfl
    le_rfl le_rfl).2 (by norm_num)

/-- With `R₀ = 1 / 2` there is no endemic equilibrium. -/
example : {x : Fin 5 → ℝ |
    (∀ j, 0 ≤ x j) ∧ field 1 1 1 (1 / 2) (1 / 2) 0 0 0 0 x = 0 ∧ 0 < x 2 + x 3} = ∅ :=
  (endemic_equilibrium_threshold one_pos one_pos zero_le_one (by norm_num) (by norm_num) le_rfl
    le_rfl le_rfl le_rfl).1 (by norm_num)

/-- With `R₀ = 2` the extinction probabilities of the branching process lie in `(0, 1)`. -/
example : ∃ ν : Fin 2 → Measure (Fin 2 → ℕ), (∀ j, IsProbabilityMeasure (ν j)) ∧
    ∀ j, 0 < extinctionProb ν j ∧ extinctionProb ν j < 1 := by
  have h := extinctionProb_threshold (Λ := 1) (α := 1) (μ := 1) (βN := 2) (βS := 2) (γN := 0)
    (γS := 0) (dN := 0) (dS := 0) one_pos one_pos zero_le_one two_pos two_pos le_rfl le_rfl le_rfl
    le_rfl
  exact ⟨_, h.1, (h.2.2.2.2 (by norm_num)).1⟩

/-- With `R₀ = 1 / 2` extinction is certain from one host of either type. -/
example : ∃ ν : Fin 2 → Measure (Fin 2 → ℕ), (∀ j, IsProbabilityMeasure (ν j)) ∧
    extinctionProb ν = 1 := by
  have h := extinctionProb_threshold (Λ := 1) (α := 1) (μ := 1) (βN := 1 / 2) (βS := 1 / 2)
    (γN := 0) (γS := 0) (dN := 0) (dS := 0) one_pos one_pos zero_le_one (by norm_num)
    (by norm_num) le_rfl le_rfl le_rfl le_rfl
  exact ⟨_, h.1, h.2.2.2.1 (by norm_num)⟩

end DomainsTest.Biology.Epidemiology.StressStructuredSIR
