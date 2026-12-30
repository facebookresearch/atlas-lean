/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SuperSpreaderReproductionNumber

/-!
# Tests for the reproduction number of the super-spreader model

For parameters whose rates are all one and whose branch probabilities are a half, the exit rates
are three, three and two, the reproduction number of the next-generation construction is one
half, and the linearized infected subsystem at the disease-free equilibrium is stable; with both
transmission coefficients raised to four the reproduction number is two and that subsystem has
an unstable mode. The reproduction number is linear in the two branch probabilities, the
sensitivity indices of each pair of parameters sum to one, the equations of the asymptomatic,
recovered and dead compartments decouple from the other five, and the eight right sides of the
model sum to zero.
-/

open Matrix
open Domains.Biology.Epidemiology.SuperSpreaderR0
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- A parameter set with unit rates, half the exposed becoming symptomatic and half
super-spreaders, and hospitalized cases as infectious as symptomatic ones. -/
private noncomputable def unitParams : Params where
  β := 1
  β' := 1
  l := 1
  κ := 1
  ρ₁ := 1 / 2
  ρ₂ := 1 / 2
  γa := 1
  γi := 1
  γr := 1
  δi := 1
  δp := 1
  δh := 1
  β_pos := by norm_num
  β'_pos := by norm_num
  l_nonneg := by norm_num
  κ_pos := by norm_num
  ρ₁_nonneg := by norm_num
  ρ₂_nonneg := by norm_num
  ρ_le_one := by norm_num
  γa_pos := by norm_num
  γi_pos := by norm_num
  γr_pos := by norm_num
  δi_pos := by norm_num
  δp_pos := by norm_num
  δh_pos := by norm_num

-- The exit rates of that parameter set are three, three and two.
example : unitParams.varpiI = 3 ∧ unitParams.varpiP = 3 ∧ unitParams.varpiH = 2 := by
  obtain ⟨hI, hP, hH⟩ := Params.varpi_eq unitParams
  refine ⟨?_, ?_, ?_⟩
  · rw [hI]; norm_num [unitParams]
  · rw [hP]; norm_num [unitParams]
  · rw [hH]; norm_num [unitParams]

-- Its reproduction number is one half, as the closed form gives.
example : R0 (transmission unitParams) (transition unitParams) = 1 / 2 := by
  obtain ⟨hI, hP, hH⟩ := Params.varpi_eq unitParams
  rw [r0_transmission_transition, hI, hP, hH]
  norm_num [unitParams]

-- The right sides of the five remaining equations do not involve the decoupled compartments.
example (p : Params) (N : ℝ) (x y : Compartment → ℝ) (hS : x .S = y .S) (hE : x .E = y .E)
    (hI : x .I = y .I) (hP : x .P = y .P) (hH : x .H = y .H) :
    field p N x .E = field p N y .E :=
  (field_decoupled p N hS hE hI hP hH).2.1

-- The eight right sides sum to zero.
example (p : Params) (N : ℝ) (x : Compartment → ℝ) :
    field p N x .S + field p N x .E + field p N x .I + field p N x .P + field p N x .A +
      field p N x .H + field p N x .R + field p N x .F = 0 :=
  sum_field_eq_zero p N x

-- With those parameters the linearized infected subsystem is stable, since the reproduction
-- number is one half.
example : (transmission unitParams - transition unitParams).IsHurwitz := by
  obtain ⟨hI, hP, hH⟩ := Params.varpi_eq unitParams
  rw [isHurwitz_iff, hI, hP, hH]
  norm_num [unitParams]

/-- The same parameters with both transmission coefficients raised to four. -/
private noncomputable def fastParams : Params :=
  { unitParams with β := 4, β' := 4, β_pos := by norm_num, β'_pos := by norm_num }

-- With those parameters the reproduction number is two, so the linearized infected subsystem has
-- an unstable mode.
example : ∃ μ ∈ spectrum ℂ ((transmission fastParams - transition fastParams).map
    (algebraMap ℝ ℂ)), 0 < μ.re := by
  obtain ⟨hI, hP, hH⟩ := Params.varpi_eq fastParams
  rw [exists_re_pos_iff, hI, hP, hH]
  norm_num [fastParams, unitParams]

-- The sensitivity indices of the two branch probabilities sum to one.
example (p : Params)
    (hR : p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
      (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) ≠ 0) :
    p.ρ₁ / (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) *
      (p.β * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH)) +
    p.ρ₂ / (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) *
      ((p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiP * p.varpiH)) = 1 :=
  (sensitivity_branch_sum_eq_one p hR).2.2

-- The sensitivity indices of the two transmission coefficients sum to one.
example (p : Params)
    (hR : p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
      (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) ≠ 0) :
    p.β / (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) *
      (p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        p.γa * p.l * p.ρ₂ / (p.varpiP * p.varpiH)) +
    p.β' / (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) *
      (p.ρ₂ / p.varpiP) = 1 :=
  (sensitivity_transmission_sum_eq_one p hR).2.2

-- The reproduction number is linear in the two branch probabilities.
example (p : Params) :
    p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) =
      (p.β * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH)) * p.ρ₁ +
        ((p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiP * p.varpiH)) * p.ρ₂ :=
  (r0_linear p).1
