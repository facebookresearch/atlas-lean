/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VectorBorneSEIRS.Susceptibles
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Tests for the vector-borne SEIRS model with random delays -/

namespace DomainsTest.Biology.Epidemiology.VectorBorneSEIRS

open Filter Topology Real MeasureTheory Set Domains.Biology.Epidemiology.VectorBorneSEIRS

-- `B = μ = μ_v = β = 1`, `d = α = 1/2`, incubation periods uniform on `[1/2, 3/2]` and an
-- exponential immunity period on `(1/2, ∞)`.
private noncomputable def ex : Parameters where
  B := 1
  μ := 1
  d := 1 / 2
  α := 1 / 2
  μv := 1
  β := 1
  t₀ := 1 / 2
  h₁ := 3 / 2
  h₂ := 3 / 2
  f₁ := fun _ => 1
  f₂ := fun _ => 1
  f₃ := fun r => exp (1 / 2) * exp (-r)
  B_eq := rfl
  μ_pos := one_pos
  d_nonneg := by norm_num
  α_nonneg := by norm_num
  μv_nonneg := zero_le_one
  β_pos := one_pos
  t₀_nonneg := by norm_num
  t₀_le_h₁ := by norm_num
  t₀_le_h₂ := by norm_num
  f₁_nonneg := fun _ _ => zero_le_one
  f₂_nonneg := fun _ _ => zero_le_one
  f₃_nonneg := fun _ _ => by positivity
  f₁_integrable := intervalIntegrable_const
  f₂_integrable := intervalIntegrable_const
  f₃_integrable := (integrableOn_exp_neg_Ioi _).const_mul _
  f₁_integral := by norm_num
  f₂_integral := by norm_num
  f₃_integral := by
    rw [integral_const_mul, integral_exp_neg_Ioi, ← exp_add]
    norm_num

-- The saturated incidence `G(x) = x / (1 + x)`.
private theorem hG : IsIncidence fun x : ℝ => x / (1 + 1 * x) :=
  isIncidence_div_one_add_mul one_pos

-- At `λ = -1` both Laplace transforms are evaluated at `0`, where they equal `1`, and
-- `-1 + 2 = 1`: the decay rate is `λ* = -1`.
private theorem decayRate_ex : ex.decayRate = -1 := by
  rw [Parameters.decayRate_eq_iff, Parameters.charFun_def]
  have h1 : ex.μv + -1 = 0 := by norm_num [ex]
  have h2 : ex.μ + -1 = 0 := by norm_num [ex]
  rw [h1, h2, Parameters.laplace₁_zero, Parameters.laplace₂_zero]
  norm_num [ex]

private theorem basicReproductionNumber_ex : ex.basicReproductionNumber = 1 / 2 := by
  rw [Parameters.basicReproductionNumber_def]
  norm_num [ex]

example : 0 < ex.expectedSurvival ∧ ex.expectedSurvival ≤ 1 :=
  ex.expectedSurvival_mem_Ioc

-- The page's bound `β E - (μ + d + α) = E - 2` is at most the decay rate `-1`.
example : ex.β * ex.expectedSurvival - (ex.μ + ex.d + ex.α) ≤ -1 := by
  have hE := ex.expectedSurvival_mem_Ioc.2
  have h := (ex.survivalBound_le_decayRate (by norm_num [ex] at hE ⊢; linarith)).1
  rwa [decayRate_ex] at h

-- Every positive solution has `limsup log I(t) / t ≤ -1`.
example {S E I R : ℝ → ℝ} (h : ex.IsPositiveSolution (fun x => x / (1 + 1 * x)) S E I R) :
    limsup (fun t => log (I t) / t) atTop ≤ -1 := by
  have := ex.limsup_log_infected_div_le_decayRate _ hG h
  rwa [decayRate_ex] at this

-- Since `R₀* = 1/2 < 1` the disease dies out exponentially fast.
example {S E I R : ℝ → ℝ} (h : ex.IsPositiveSolution (fun x => x / (1 + 1 * x)) S E I R) :
    Tendsto I atTop (𝓝 0) := by
  obtain ⟨-, -, -, hI⟩ := ex.exists_limsup_log_infected_div_lt _ hG h
    (Or.inl (by rw [basicReproductionNumber_ex]; norm_num))
  exact hI

-- The susceptibles tend to `1` in the mean.
example {S E I R : ℝ → ℝ} (h : ex.IsPositiveSolution (fun x => x / (1 + 1 * x)) S E I R) :
    Tendsto (fun t => 1 / t * ∫ ξ in ex.t₀..t, S ξ) atTop (𝓝 1) := by
  have := ex.tendsto_average_susceptible _ hG h
    (Or.inl (by rw [basicReproductionNumber_ex]; norm_num))
  simpa [ex] using this

-- The disease-free equilibrium is Lyapunov stable.
example : MathlibExt.Dynamics.DelayEquilibriumStability.IsLyapunovStable
    (fun x : ℝ → ℝ × ℝ => ∃ S E I R, ex.IsPositiveSolution (fun x => x / (1 + 1 * x)) S E I R ∧
      ∀ t, x t = (S (t + ex.t₀), I (t + ex.t₀))) ((1 : ℝ), (0 : ℝ)) :=
  ex.isLyapunovStable_diseaseFree _ hG (Or.inl (by rw [basicReproductionNumber_ex]; norm_num))

end DomainsTest.Biology.Epidemiology.VectorBorneSEIRS
