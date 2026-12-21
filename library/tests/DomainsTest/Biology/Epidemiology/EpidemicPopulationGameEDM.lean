/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EpidemicPopulationGameEDM

/-!
# Tests for the SIRS epidemic population game with a dynamic payoff mechanism

Two strategies with transmission levels `β = (2, 3)` and costs `c = (1, 0)`, the rates
`σ = γ = ω = 1` (so `η = 1/2`), the design parameters `υ = ρ* = 1` and the budget `c* = 1/2`:

* the data are admissible (the convexity condition is vacuous for two strategies);
* `x* = (1/2, 1/2)` is the unique minimizer of the optimal endemic transmission rate, so
  `β* = 5/2`, `I* = R* = 3/10`, and the budget is in Case I, so `𝔔* = {0}` and `r* = c̃ = (1, 0)`;
* for every bounded, Nash stationary and `δ`-passive protocol with (10d), the theorem gives that
  `𝔼* = {(3/10, 3/10, (1/2, 1/2))} × {0}` is globally asymptotically stable in the sense of the
  source's Definition 6 and, along every solution with `I(0) > 0`, `𝓑 → 5/2` and, for every
  `ε > 0`, the eventual bound `c* + ε = 1/2 + ε` on the average reward;
* Smith's protocol with `λ = T̄ = 1` is such a protocol (item 4 of the theorem), so along every
  solution of the closed loop under Smith's protocol with `I(0) > 0`, `𝓑 → 5/2` and the
  average reward is eventually at most `1/2 + ε` for every `ε > 0`;
* the constant trajectory `(I, R, q, x) = (3/10, 3/10, 0, (1/2, 1/2))` at the endemic equilibrium
  solves the closed loop under Smith's protocol, so these solutions exist.
-/

open Filter
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.EpidemicPopulationGameEDM

open Domains.Biology.Epidemiology.EpidemicPopulationGameEDM
open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.GameTheory.EvolutionaryDynamicsModel
open MathlibExt.GameTheory.ImpartialPairwiseComparison

-- The data of the example.
noncomputable def D : Data 2 where
  β := ![2, 3]
  c := ![1, 0]
  σ := 1
  γ := 1
  ω := 1
  υ := 1
  ρ := 1
  cstar := 1 / 2

-- The last of the two strategies.
theorem top_eq : (⊤ : Fin 2) = 1 := rfl

-- The data are admissible.
theorem hD : D.IsAdmissible where
  strictMono_β := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [D]; norm_num
  strictAnti_c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [D]
  convex := fun i j k hij hjk => absurd k.isLt (by omega)
  cstar_pos := by norm_num [D]
  cstar_lt := by norm_num [D, Data.ctilde, top_eq]
  ρ_pos := by norm_num [D]

-- `(1/2, 1/2)` attains the optimal endemic transmission rate.
theorem isOptimal_half : D.IsOptimal ![1 / 2, 1 / 2] := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩, ?_,
    fun y hy hc => ?_⟩
  · simp [Data.ctilde, D, dotProduct, Fin.sum_univ_two, top_eq]
  · have h1 := hy.2
    simp only [Fin.sum_univ_two] at h1
    simp only [Data.ctilde, D, dotProduct, Fin.sum_univ_two, top_eq] at hc ⊢
    norm_num at hc ⊢
    linarith

-- `x* = (1/2, 1/2)`.
theorem xstar_eq : D.xstar = ![1 / 2, 1 / 2] := by
  obtain ⟨y, -, huniq⟩ := D.exists_unique_isOptimal hD.strictMono_β hD.strictAnti_c hD.convex
    hD.cstar_pos hD.cstar_lt
  rw [huniq _ (D.isOptimal_xstar hD), huniq _ isOptimal_half]

-- `β* = 5/2`.
theorem betaStar_eq : D.betaStar = 5 / 2 := by
  rw [Data.betaStar, xstar_eq]
  simp [D, dotProduct, Fin.sum_univ_two]
  norm_num

/-- `x* = (1/2, 1/2)` and `β* = 5/2`. -/
example : D.xstar = ![1 / 2, 1 / 2] ∧ D.betaStar = 5 / 2 := ⟨xstar_eq, betaStar_eq⟩

/-- `I* = R* = 3/10`. -/
example : D.Istar = 3 / 10 ∧ D.Rstar = 3 / 10 := by
  rw [Data.Istar, Data.Rstar, betaStar_eq]
  simp only [Data.η, D]
  norm_num

-- The budget is in Case I.
theorem not_isCaseII : ¬ D.IsCaseII := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp [D, Data.ctilde, top_eq] at hi

/-- Case I: `𝔔* = {0}`, and `r* = c̃ = (1, 0)` since `x*` has no zero entry. -/
example : D.Qstar = {0} ∧ D.rstar = ![1, 0] := by
  refine ⟨?_, ?_⟩
  · simp [Data.Qstar, Data.qUpper, Data.qLower, not_isCaseII]
  · ext i
    simp only [Data.rstar, xstar_eq]
    fin_cases i <;> simp [Data.ctilde, D, top_eq]

/-- For every bounded, Nash stationary and `δ`-passive protocol with (10d), `𝔼*` is globally
asymptotically stable in the sense of the source's Definition 6, and along every solution with
`I(0) > 0` the transmission rate tends to `β*` and, for every `ε > 0`, the average reward is
eventually at most `c* + ε`. -/
example {T : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ} {Tbar : ℝ}
    (hT : ∀ y ∈ simplex 2, ∀ p i j, 0 ≤ T y p i j ∧ T y p i j ≤ Tbar)
    (hNS : IsNashStationary T) {S P : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    (hS : IsDeltaPassive T S P)
    (h10d : ∀ y ∈ simplex 2, ∀ p, ∀ α : ℝ, 1 ≤ α → P (y, p) ≤ P (y, α • p)) :
    D.IsAttractingZeroSet T S D.equilibriumSet ∧
      ∀ (I R q : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ), IsSolution D T I R q x → 0 < I 0 →
        Tendsto (fun t => D.β ⬝ᵥ x t) atTop (𝓝 D.betaStar) ∧
        ∀ ε > 0, ∀ᶠ t in atTop, x t ⬝ᵥ (q t • D.β + D.rstar) ≤ D.cstar + ε := by
  obtain ⟨-, -, -, hthm, -⟩ := convergence_to_optimal_endemic_equilibrium D hD
    (by norm_num [D]) (by norm_num [D]) (by norm_num [D]) (by norm_num [D]) (by norm_num [D])
  obtain ⟨hgas, hlim⟩ := hthm T Tbar S P hT hNS hS h10d
  exact ⟨hgas, fun I R q x hsol hI0 => ⟨(hlim I R q x hsol hI0).2.2.1,
    (hlim I R q x hsol hI0).2.2.2.1 not_isCaseII⟩⟩

/-- Smith's protocol with `λ = T̄ = 1` meets the conditions of the theorem, so along every solution
of the closed loop under it with `I(0) > 0` the transmission rate tends to `β* = 5/2` and the
average reward is eventually at most `c* + ε = 1/2 + ε` for every `ε > 0`. -/
example : ∀ (I R q : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ),
    IsSolution D (ipcProtocol fun _ => smithRate 1 1) I R q x → 0 < I 0 →
      Tendsto (fun t => D.β ⬝ᵥ x t) atTop (𝓝 (5 / 2)) ∧
      ∀ ε > 0, ∀ᶠ t in atTop, x t ⬝ᵥ (q t • D.β + D.rstar) ≤ 1 / 2 + ε := by
  obtain ⟨-, -, -, hthm, hipc⟩ := convergence_to_optimal_endemic_equilibrium D hD
    (by norm_num [D]) (by norm_num [D]) (by norm_num [D]) (by norm_num [D]) (by norm_num [D])
  obtain ⟨hT, hNS, hS, h10d⟩ := hipc _ _ (isIPCRates_smith one_pos one_pos)
  intro I R q x hsol hI0
  obtain ⟨-, -, hB, hr, -⟩ := (hthm _ _ _ _ hT hNS hS h10d).2 I R q x hsol hI0
  refine ⟨by rwa [betaStar_eq] at hB, fun ε hε => ?_⟩
  have := hr not_isCaseII ε hε
  simpa [D] using this

/-- The constant trajectory `(I, R, q, x) = (3/10, 3/10, 0, (1/2, 1/2))` at the endemic equilibrium
solves the closed loop under Smith's protocol with `λ = T̄ = 1`. -/
example : IsSolution D (ipcProtocol fun _ => smithRate 1 1) (fun _ => 3 / 10) (fun _ => 3 / 10)
    (fun _ => 0) (fun _ => ![1 / 2, 1 / 2]) := by
  have hB : D.β ⬝ᵥ ![1 / 2, 1 / 2] = 5 / 2 := by
    simp [D, dotProduct, Fin.sum_univ_two]
    norm_num
  have hη : D.toParameters.η = 1 / 2 := by
    rw [Data.toParameters_η]
    simp only [Data.η, D]
    norm_num
  have hσ : D.toParameters.σ = 1 := by
    rw [Data.toParameters_σ]
    rfl
  have hIhat : D.toParameters.Ihat (5 / 2) = 3 / 10 := by
    simp only [Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.Parameters.Ihat, hη, hσ]
    norm_num
  have hRhat : D.toParameters.Rhat (5 / 2) = 3 / 10 := by
    simp only [Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.Parameters.Rhat, hη, hσ]
    norm_num
  have hβbar : D.toParameters.βbar = 5 / 2 := betaStar_eq
  have hr : D.rstar = ![1, 0] := by
    ext i
    simp only [Data.rstar, xstar_eq]
    fin_cases i <;> simp [Data.ctilde, D, top_eq]
  have hp : D.payoff 0 = 0 := by
    rw [Data.payoff, hr]
    ext i
    fin_cases i <;> simp [D]
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · convert hasDerivWithinAt_const t (Set.Ici 0) (3 / 10 : ℝ) using 1
    simp only [hB]
    norm_num [D]
  · convert hasDerivWithinAt_const t (Set.Ici 0) (3 / 10 : ℝ) using 1
    norm_num [D]
  · convert hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ) using 1
    simp only [Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.Parameters.plannerRate, hB,
      hIhat, hRhat, hβbar, hη]
    ring
  · convert hasDerivWithinAt_const t (Set.Ici 0) (![1 / 2, 1 / 2] : Fin 2 → ℝ) using 1
    simp only [hp]
    ext i
    simp [meanDynamic, ipcProtocol, smithRate]
  · exact ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

end DomainsTest.Biology.Epidemiology.EpidemicPopulationGameEDM
