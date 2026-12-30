/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.PhaseTypeGonotrophicCycle

/-!
# Tests for the phase-type gonotrophic cycle model

With one biting phase left at rate $1$ (an exponential biting time) and all other rates equal to
$1$, the probability of leaving the biting stage alive is $\tau = 1/2$, the expected number of
gonotrophic cycles is $n_G = 8/7$, and the basic offspring number of a recruitment with
$\phi_V = \phi$ and $\phi_J = 0$ is $\mathcal N_0 = \phi/7$. So logistic recruitment with
$\phi = 14$ and carrying capacity $K_J > 0$ gives a positive equilibrium with $J = K_J/2$, and
linear recruitment gives one for $\phi = 7$ but not for $\phi = 14$.
-/

namespace DomainsTest.Biology.PopulationDynamics.PhaseTypeGonotrophicCycle

open Matrix Domains.Biology.PopulationDynamics.PhaseTypeGonotrophicCycle

-- One biting phase left at rate `1`; all other rates equal to `1`.
noncomputable def P₁ : Params 1 where
  initial := ![1]
  rates := !![-1]
  maturation := 1
  juvenileDeath := 1
  adultDeath := 1
  ovipositionExit := 1
  restExit := 1

theorem admissible_P₁ : P₁.Admissible where
  isStochasticVector_initial := ⟨fun _ ↦ by simp [P₁], by simp [P₁]⟩
  isTransientSubgenerator_rates := ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun i ↦ by fin_cases i; simp [P₁], fun i ↦ by fin_cases i; simp [P₁]⟩
  maturation_pos := one_pos
  juvenileDeath_pos := one_pos
  adultDeath_pos := one_pos
  ovipositionExit_pos := one_pos
  restExit_pos := one_pos

-- The probability of leaving the biting stage alive is `1/2`.
theorem survival_P₁ : P₁.survival = 1 / 2 := by
  rw [Params.survival_eq]
  simp [P₁, dotProduct, Matrix.mulVec]
  norm_num

-- The expected number of gonotrophic cycles is `8/7`.
theorem cycles_P₁ : P₁.cycles = 8 / 7 := by
  rw [Params.cycles_eq, survival_P₁]
  simp only [P₁]
  norm_num

-- The basic offspring number is `φ₀/7`.
theorem offspringNumber_P₁ (φ₀ : ℝ) : P₁.offspringNumber φ₀ 0 = φ₀ / 7 := by
  rw [Params.offspringNumber_zero_eq P₁ admissible_P₁, survival_P₁, cycles_P₁]
  simp only [P₁]
  ring

-- Logistic recruitment with `φ = 14` (`𝒩₀ = 2`) has a positive equilibrium, with `J = K/2`.
example (K : ℝ) (hK : 0 < K) :
    (∃ J B V R, P₁.IsPositiveEquilibrium (fun V J ↦ 14 * (1 - J / K) * V) J B V R) ∧
      ∀ J B V R, P₁.IsPositiveEquilibrium (fun V J ↦ 14 * (1 - J / K) * V) J B V R →
        J = K / 2 := by
  have h := P₁.exists_isPositiveEquilibrium_logistic_iff admissible_P₁ (φ₀ := 14) (by norm_num) hK
  rw [offspringNumber_P₁] at h
  refine ⟨h.1.2 (by norm_num), fun J B V R hJ ↦ ?_⟩
  rw [h.2.1 J B V R hJ]
  ring

-- Linear recruitment has a positive equilibrium for `φ = 7` (`𝒩₀ = 1`) but not for `φ = 14`.
example : ∃ J B V R, P₁.IsPositiveEquilibrium (fun V _ ↦ 7 * V) J B V R := by
  rw [P₁.exists_isPositiveEquilibrium_linear_iff admissible_P₁, offspringNumber_P₁]
  norm_num

example : ¬ ∃ J B V R, P₁.IsPositiveEquilibrium (fun V _ ↦ 14 * V) J B V R := by
  rw [P₁.exists_isPositiveEquilibrium_linear_iff admissible_P₁, offspringNumber_P₁]
  norm_num

end DomainsTest.Biology.PopulationDynamics.PhaseTypeGonotrophicCycle
