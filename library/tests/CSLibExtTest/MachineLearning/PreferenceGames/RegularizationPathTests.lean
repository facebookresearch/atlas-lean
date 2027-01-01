/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceGames.RegularizationPath
import Mathlib.Tactic

/-!
# Tests for the path of regularized Nash equilibria

* `nashPath_spec` and `tendsto_nashPath_atTop`: the hypothesis of the theorem holds for every
  preference, with the equilibria chosen by the existence theorem of the regularized game.
* `tendsto_condorcet`: with a Condorcet winner, the equilibria tend to its point mass as the
  regularization vanishes.
* `rps_eq_uniform`: for rock-paper-scissors with the uniform reference, every equilibrium is
  uniform, and the uniform law is the von Neumann winner closest to the reference.
* `nashPath_unit`: with one answer, the equilibrium is the reference for every `τ`.
-/

open Cslib.MachineLearning.PreferenceGame MeasureTheory InformationTheory Filter Topology

namespace CSLibExtTest.MachineLearning.PreferenceGames.RegularizationPath

section General

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- The regularized Nash equilibrium for each `τ > 0`, chosen by the existence theorem.
noncomputable def nashPath [Nonempty Y] {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (τ : ℝ) : PMF Y :=
  if h : 0 < τ then Classical.choose (exists_nashEquilibrium hP hμ h) else μ

-- The chosen equilibria satisfy the hypothesis of the theorem.
theorem nashPath_spec [Nonempty Y] {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) :
    ∀ τ, 0 < τ →
      IsMaxOn (fun σ => regularizedPreference P μ τ σ (nashPath hP hμ τ)) Set.univ
          (nashPath hP hμ τ) ∧
        IsMinOn (fun σ => regularizedPreference P μ τ (nashPath hP hμ τ) σ) Set.univ
          (nashPath hP hμ τ) := by
  intro τ hτ
  have h := (Classical.choose_spec (exists_nashEquilibrium hP hμ hτ)).1
  simp only [nashPath, hτ, ↓reduceDIte]
  exact (h _ _).2 ⟨rfl, rfl⟩

-- For every preference, the chosen equilibria tend to the reference as `τ → ∞`.
theorem tendsto_nashPath_atTop [Nonempty Y] {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (y : Y) :
    Tendsto (fun τ => (nashPath hP hμ τ y).toReal) atTop (𝓝 (μ y).toReal) :=
  (regularized_nash_path hP hμ (nashPath_spec hP hμ)).2.2.2.2.1 y

-- With a Condorcet winner `y₀`, the equilibria tend to the point mass at `y₀` as `τ → 0⁺`.
theorem tendsto_condorcet [Nonempty Y] {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {π : ℝ → PMF Y}
    (hπ : ∀ τ, 0 < τ →
      IsMaxOn (fun σ => regularizedPreference P μ τ σ (π τ)) Set.univ (π τ) ∧
        IsMinOn (fun σ => regularizedPreference P μ τ (π τ) σ) Set.univ (π τ))
    {y₀ : Y} (hy₀ : ∀ y', y' ≠ y₀ → 1 / 2 < P y₀ y') (y : Y) :
    Tendsto (fun τ => (π τ y).toReal) (𝓝[>] 0) (𝓝 (PMF.pure y₀ y).toReal) := by
  refine (regularized_nash_path hP hμ hπ).2.2.2.2.2.2 (PMF.pure y₀)
    ⟨(Unregularized.isVonNeumannWinner_iff_eq_pure hP hy₀).2 rfl, fun πs hs => ?_⟩ y
  rw [(Unregularized.isVonNeumannWinner_iff_eq_pure hP hy₀).1 hs]

end General

/-! ### Rock-paper-scissors -/

section RockPaperScissors

-- Rock `0`, paper `1` and scissors `2`: `i + 1` beats `i`.
noncomputable def rps (i j : Fin 3) : ℝ := if i = j then 1 / 2 else if j = i + 1 then 0 else 1

theorem rps_add_swap : ∀ y y', rps y y' + rps y' y = 1 := by
  intro y y'
  fin_cases y <;> fin_cases y' <;> norm_num [rps]

-- The uniform law on the three responses.
noncomputable def unif3 : PMF (Fin 3) :=
  PMF.ofFintype (fun _ => 3⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem unif3_toReal (y : Fin 3) : (unif3 y).toReal = 1 / 3 := by
  simp [unif3, ENNReal.toReal_inv]

theorem unif3_ne_zero (y : Fin 3) : unif3 y ≠ 0 := by
  simp [unif3]

-- Against the uniform law every response has preference `1/2`.
theorem preferenceAgainst_rps (y : Fin 3) :
    preferenceAgainst rps unif3 y = 1 / 2 := by
  simp only [preferenceAgainst, unif3_toReal, Fin.sum_univ_three]
  fin_cases y <;> norm_num [rps]

-- The uniform law is its own best response.
theorem bestResponse_rps {τ : ℝ} (hτ : 0 < τ) :
    bestResponse rps unif3 τ unif3 =
      unif3 := by
  have h := (bestResponse_spec (P := rps) unif3_ne_zero hτ unif3).2.1
  refine PMF.ext fun y => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h y]
  simp only [preferenceAgainst_rps, Fin.sum_univ_three, unif3_toReal]
  have he : 0 < Real.exp (1 / 2 / τ) := Real.exp_pos _
  field_simp
  ring

-- For rock-paper-scissors with the uniform reference, every regularized equilibrium is uniform,
-- and the uniform law is the von Neumann winner closest to the reference.
theorem rps_eq_uniform {π : ℝ → PMF (Fin 3)}
    (hπ : ∀ τ, 0 < τ →
      IsMaxOn (fun σ => regularizedPreference rps unif3 τ σ (π τ))
          Set.univ (π τ) ∧
        IsMinOn (fun σ => regularizedPreference rps unif3 τ (π τ) σ)
          Set.univ (π τ)) :
    (∀ τ, 0 < τ → π τ = unif3) ∧
      Unregularized.IsVonNeumannWinner rps unif3 ∧
      ∀ πs, Unregularized.IsVonNeumannWinner rps πs →
        (klDiv unif3.toMeasure
          unif3.toMeasure).toReal ≤
        (klDiv πs.toMeasure unif3.toMeasure).toReal := by
  have hconst : ∀ τ, 0 < τ → π τ = unif3 := by
    intro τ hτ
    obtain ⟨πs, h1, -, -, h4, -⟩ := exists_nashEquilibrium rps_add_swap unif3_ne_zero hτ
    rw [((h1 _ _).1 (hπ τ hτ)).1, (h4 _).1 (bestResponse_rps hτ)]
  refine ⟨hconst, ?_⟩
  have hpath := regularized_nash_path rps_add_swap unif3_ne_zero hπ
  obtain ⟨πh, hh, -⟩ := hpath.2.2.2.2.2.1
  have heq : πh = unif3 := PMF.ext fun y => by
    have h2 : Tendsto (fun τ => (π τ y).toReal) (𝓝[>] 0)
        (𝓝 (unif3 y).toReal) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun τ hτ => by
        simp only [hconst τ hτ])
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      (tendsto_nhds_unique (hpath.2.2.2.2.2.2 πh hh y) h2)
  rw [heq] at hh
  exact hh

end RockPaperScissors

/-! ### One answer -/

-- With one answer, the equilibrium is the reference for every `τ`.
theorem nashPath_unit {P : Unit → Unit → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) {μ : PMF Unit}
    (hμ : ∀ y, μ y ≠ 0) (τ : ℝ) : nashPath hP hμ τ = μ := by
  have h1 : ∀ p : PMF Unit, p () = 1 := fun p => by simpa [tsum_fintype] using p.tsum_coe
  exact PMF.ext fun y => by rw [h1, h1]

end CSLibExtTest.MachineLearning.PreferenceGames.RegularizationPath
