/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SISVaccinationRadiiStability

/-!
# Tests for the stability of the disease-free equilibrium of the SIS model with vaccination

The disease-free equilibrium of a one-class model with $\mathcal R_0 = \pi / 5 < 1$ is locally
exponentially stable, and with $\mathcal R_0 = \pi > 1$ it is unstable.
-/

namespace DomainsTest.Biology.Epidemiology.SISVaccinationRadiiStability

open Domains.Biology.Epidemiology.SISVaccinationRadii
open MathlibExt.Analysis.ODE Real

-- One class with radius `1`, probability `1`, no vaccination, `β = φ = ρ = 1` and recovery
-- rate `λ`.
noncomputable def p₁ (lam : ℝ) (hlam : 0 < lam) : Params 1 where
  r := fun _ => 1
  P := fun _ => 1
  θ := fun _ => 0
  β := 1
  lam := lam
  φ := 1
  ρ := 1
  r_pos := fun _ => one_pos
  P_nonneg := fun _ => zero_le_one
  P_sum := by simp
  θ_nonneg := fun _ => le_rfl
  β_pos := one_pos
  lam_pos := hlam
  φ_pos := one_pos
  ρ_pos := one_pos

-- With `λ = 5`, `R₀ = π / 5 < 1`, so the disease-free equilibrium is locally exponentially stable.
example : IsLocallyExponentiallyStable (field (p₁ 5 (by norm_num)))
    (diseaseFree (p₁ 5 (by norm_num))) := by
  refine diseaseFree_isLocallyExponentiallyStable _ ?_
  rw [reproductionNumber_eq]
  simp only [p₁]
  norm_num
  linarith [pi_le_four]

-- With `λ = 1`, `R₀ = π > 1`, so the disease-free equilibrium is unstable.
example : ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 1 ⊕ Fin 1 → ℝ, ‖x₀ - diseaseFree (p₁ 1 one_pos)‖ < δ ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 1 ⊕ Fin 1 → ℝ, x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field (p₁ 1 one_pos) (x t)) t) ∧
        ε ≤ ‖x T - diseaseFree (p₁ 1 one_pos)‖ := by
  refine diseaseFree_unstable _ ?_
  rw [reproductionNumber_eq]
  simp only [p₁]
  norm_num
  linarith [two_le_pi]

end DomainsTest.Biology.Epidemiology.SISVaccinationRadiiStability
