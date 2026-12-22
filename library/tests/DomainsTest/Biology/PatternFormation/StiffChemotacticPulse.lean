/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.StiffChemotacticPulse

/-! # Tests for the stiff-response travelling pulse

A worked example with $\epsilon = 1$, $\chi_S = 2/3$, $\chi_N = 1$, $D_S = 1$, $\alpha = 3/16$ and
$D_\rho = 1$: the speed equation holds at $\sigma = 1/2$, where $A = 3/4$,
$\lambda^- = 3/4 > 0 > -1/4 = \lambda^+$ and $\sqrt{4D_S\alpha + \sigma^2} = 1$, so $1/2$ is the
pulse speed and the chemoattractant has a critical point at the peak. Without self-attraction
($\chi_S = 0$, $\chi_N = 2/3$) the root of the speed equation is again $1/2$, where
$\lambda^- = \lambda^+ = 0$, so no pulse exists there. The profile and cluster theorems are applied
to these parameters.
-/

namespace DomainsTest.Biology.PatternFormation.StiffChemotacticPulse

open Filter Topology
open Domains.Biology.PatternFormation.StiffChemotacticPulse

/-- Without self-attraction, $\chi_N = 2/3$ and $\epsilon = 1$, the root of the speed equation is
$1/2$; no pulse exists there, as $\lambda^- = \lambda^+ = 0$. -/
example (σ : ℝ) (hσ : σ ∈ Set.Ioo 0 (1 : ℝ)⁻¹)
    (h : (2 / 3 : ℝ) - σ / (1 - (1 * σ) ^ 2) = 0 * σ / √(4 * 1 * 1 + σ ^ 2)) : σ = 1 / 2 := by
  obtain ⟨σ₀, -, huniq⟩ := existsUnique_pulse_speed (χS := 0) (χN := 2 / 3) (ε := 1) (DS := 1)
    (α := 1) (by norm_num) le_rfl one_pos (by norm_num)
  rw [huniq σ ⟨hσ, h⟩, huniq (1 / 2) ⟨by norm_num, by norm_num⟩]

/-- In the worked example the speed is $1/2$. -/
example (σ : ℝ) (hσ : σ ∈ Set.Ioo 0 (1 : ℝ)⁻¹)
    (h : (1 : ℝ) - σ / (1 - (1 * σ) ^ 2) = 2 / 3 * σ / √(4 * 1 * (3 / 16) + σ ^ 2)) :
    σ = 1 / 2 := by
  obtain ⟨σ₀, -, huniq⟩ := existsUnique_pulse_speed (χS := 2 / 3) (χN := 1) (ε := 1) (DS := 1)
    (α := 3 / 16) one_pos (by norm_num) one_pos (by norm_num)
  have hhalf : (1 : ℝ) - 1 / 2 / (1 - (1 * (1 / 2)) ^ 2) =
      2 / 3 * (1 / 2) / √(4 * 1 * (3 / 16) + (1 / 2) ^ 2) := by
    rw [show (4 : ℝ) * 1 * (3 / 16) + (1 / 2) ^ 2 = 1 by norm_num, Real.sqrt_one]
    norm_num
  rw [huniq σ ⟨hσ, h⟩, huniq (1 / 2) ⟨by norm_num, hhalf⟩]

/-- In the worked example, with $\beta = \rho_0 = 1$, the derivative of $S = K * \beta\rho$ vanishes
at the peak, and the total mass is $1/\lambda^- + 1/|\lambda^+| = 16/3$. -/
example :
    let A : ℝ := 1 - (1 * (1 / 2)) ^ 2
    let lm : ℝ := (-(1 / 2) + (2 / 3 + 1) * A) / 1
    let lp : ℝ := (-(1 / 2) + (1 - 2 / 3) * A) / 1
    let ρ : ℝ → ℝ := fun z => if z ≤ 0 then 1 * Real.exp (lm * z) else 1 * Real.exp (lp * z)
    let a₃ : ℝ := 1 / 2 / (2 * 1)
    let a₂ : ℝ := √(a₃ ^ 2 + 3 / 16 / 1)
    let a₁ : ℝ := 1 / (2 * a₂ * 1)
    let K : ℝ → ℝ := fun z => a₁ * Real.exp (-a₂ * |z| - a₃ * z)
    let S : ℝ → ℝ := fun z => ∫ y, K (z - y) * (1 * ρ y)
    (∫ z, ρ z) = 16 / 3 ∧ deriv S 0 = 0 := by
  intro A lm lp ρ a₃ a₂ a₁ K S
  have hA : A = 3 / 4 := by norm_num [A]
  have h := pulse_speed_equation (Dρ := 1) (DS := 1) (α := 3 / 16) (β := 1) (ε := 1)
    (σ := 1 / 2) (χS := 2 / 3) (χN := 1) (ρ₀ := 1) one_pos one_pos (by norm_num) one_ne_zero
    one_ne_zero (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, h.2.2.2 ?_⟩
  · rw [h.1]
    norm_num [lm, lp, A, abs_of_neg]
  · rw [show (4 : ℝ) * 1 * (3 / 16) + (1 / 2) ^ 2 = 1 by norm_num, Real.sqrt_one]
    norm_num

/-- The profile theorem in the worked example: behind the peak the density is
$\rho(0)e^{3z/4}$. -/
example {ρ S N : ℝ → ℝ} (hSl : ∀ z < 0, 0 < deriv S z) (hSr : ∀ z, 0 < z → deriv S z < 0)
    (hN : ∀ z, 0 < deriv N z) (hρ : ∀ z ≠ 0, DifferentiableAt ℝ ρ z)
    (hρ' : ∀ z ≠ 0, DifferentiableAt ℝ (deriv ρ) z) (hρ0 : ContinuousAt ρ 0)
    (hbot : Tendsto ρ atBot (𝓝 0)) (htop : Tendsto ρ atTop (𝓝 0))
    (heq : ∀ z ≠ 0, -(1 / 2) * deriv ρ z = 1 * deriv (deriv ρ) z -
      deriv (fun y => ρ y * (2 / 3 * max (1 - (1 * (-(1 / 2) * deriv S y) / deriv S y) ^ 2) 0 *
          Real.sign (deriv S y)) +
        ρ y * (1 * max (1 - (1 * (-(1 / 2) * deriv N y) / deriv N y) ^ 2) 0 *
          Real.sign (deriv N y))) z)
    (z : ℝ) (hz : z ≤ 0) : ρ z = ρ 0 * Real.exp (3 / 4 * z) := by
  have h := (travelling_pulse_profile (Dρ := 1) (χS := 2 / 3) (χN := 1) (ε := 1) (σ := 1 / 2)
    one_pos (by norm_num) hSl hSr hN hρ hρ' hρ0 hbot htop heq).1 z hz
  rw [h]
  norm_num

/-- The cluster theorem for $\chi_S = 2$ and $D_\rho = 1$: $\rho(x) = \rho(0)e^{-2|x|}$. -/
example {ρ S : ℝ → ℝ} (hS : ∀ x, ∃ d, HasDerivAt S d x ∧ Real.sign d = -Real.sign x)
    (hρ : ∀ x ≠ 0, DifferentiableAt ℝ ρ x) (hρ' : ∀ x ≠ 0, DifferentiableAt ℝ (deriv ρ) x)
    (hρ0 : ContinuousAt ρ 0) (hbot : Tendsto ρ atBot (𝓝 0)) (htop : Tendsto ρ atTop (𝓝 0))
    (heq : ∀ x ≠ 0,
      1 * deriv (deriv ρ) x - deriv (fun y => ρ y * (2 * Real.sign (deriv S y))) x = 0)
    (x : ℝ) : ρ x = ρ 0 * Real.exp (-2 * |x|) := by
  rw [cluster_profile one_pos hS hρ hρ' hρ0 hbot htop heq x]
  norm_num

end DomainsTest.Biology.PatternFormation.StiffChemotacticPulse
