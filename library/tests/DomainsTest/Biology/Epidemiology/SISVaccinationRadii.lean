/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SISVaccinationRadii

/-!
# Tests for the SIS model with vaccination and heterogeneous interaction radii

A one-class parameter set, the disease-free equilibrium, the basic reproduction number for a
constant vaccination rate, the variance form of the second moment of the radius, and the endemic
equilibrium above the threshold.
-/

namespace DomainsTest.Biology.Epidemiology.SISVaccinationRadii

open Domains.Biology.Epidemiology.SISVaccinationRadii
open Real

-- One class with radius `1`, probability `1`, no vaccination and `β = λ = φ = ρ = 1`.
noncomputable def p₁ : Params 1 where
  r := fun _ => 1
  P := fun _ => 1
  θ := fun _ => 0
  β := 1
  lam := 1
  φ := 1
  ρ := 1
  r_pos := fun _ => one_pos
  P_nonneg := fun _ => zero_le_one
  P_sum := by simp
  θ_nonneg := fun _ => le_rfl
  β_pos := one_pos
  lam_pos := one_pos
  φ_pos := one_pos
  ρ_pos := one_pos

-- Its basic reproduction number is `π > 1`.
example : reproductionNumber p₁ = π := by
  rw [reproductionNumber_eq]
  simp [p₁]

-- The disease-free equilibrium has `s = φ / (φ + θ) = 1`.
example : diseaseFree p₁ (.inr 0) = 1 := by
  rw [diseaseFree_inr]
  simp [p₁]

-- Since `π > 1`, the model has an endemic equilibrium in the region.
example : ∃ x ∈ region 1, field p₁ x = 0 ∧ x ≠ diseaseFree p₁ := by
  refine (endemic_equilibrium p₁).1.2 ?_
  have : reproductionNumber p₁ = π := by rw [reproductionNumber_eq]; simp [p₁]
  rw [this]
  linarith [two_le_pi]

-- For a constant vaccination rate, `⟨r²⟩ = ⟨r⟩² + Var r`; here all radii equal `1`.
example : ∑ j, p₁.P j * p₁.r j ^ 2 =
    (∑ j, p₁.P j * p₁.r j) ^ 2 + ∑ j, p₁.P j * (p₁.r j - ∑ k, p₁.P k * p₁.r k) ^ 2 :=
  (reproductionNumber_of_const p₁ (θ₀ := 0) fun _ => rfl).2

end DomainsTest.Biology.Epidemiology.SISVaccinationRadii
