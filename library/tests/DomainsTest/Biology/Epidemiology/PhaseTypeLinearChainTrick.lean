/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PhaseTypeLinearChainTrick
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the mean-field equations of phase-type dwell times

* An exponential dwell time of rate $1$ is a valid phase-type representation with one phase; with
  unit inflow from an empty state, its mean-field amount $x$ satisfies $\dot x = 1 - x$, and the
  total outflow is $x$.
* The hypoexponential dwell time with rates $1$ and $2$ gives, for a continuous inflow $I$, the
  chain $\dot x_1 = I - x_1$, $\dot x_2 = x_1 - 2 x_2$.
* Exits of rates $1$ and $3$, routed with probabilities $(1/2, 1/2)$ and $(0, 1)$, act as one exit
  of rate $4$ with routing probabilities $1/8$ and $7/8$.
-/

namespace DomainsTest.Biology.PhaseTypeLinearChainTrick

open Matrix Filter Topology
open WantedExt.Biology.PhaseTypeSpeciationWanted
open Domains.Biology.Epidemiology.PhaseTypeLinearChainTrick

/-- The transient generator `(-1)` of an exponential time of rate `1`. -/
private noncomputable def A₁ : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => -1

/-- The initial phase probabilities `(1)`. -/
private def α₁ : Fin 1 → ℝ := fun _ => 1

private theorem exp_A₁ (z : ℝ) : NormedSpace.exp (z • A₁) 0 0 = Real.exp (-z) := by
  rw [A₁, ← diagonal_smul, Matrix.exp_diagonal, diagonal_apply_eq, Pi.coe_exp,
    ← Real.exp_eq_exp_ℝ]
  simp

private theorem isValidPH_one : IsValidPH α₁ A₁ := by
  refine ⟨⟨fun _ => by simp [α₁], by simp [α₁]⟩, ⟨fun i j h => absurd (Subsingleton.elim i j) h,
    fun i => by fin_cases i; simp [A₁], fun i => by fin_cases i; simp [A₁]⟩, by simp [A₁], ?_⟩
  have h : (fun z => phaseTypeSurvival α₁ A₁ z) = fun z => Real.exp (-z) := by
    funext z
    simp [phaseTypeSurvival, α₁, dotProduct, mulVec, exp_A₁]
  rw [h]
  exact Real.tendsto_exp_neg_atTop_nhds_zero

/-- With unit inflow from an empty state, the amount `x` of an exponential dwell time of rate `1`
satisfies `x' = 1 - x`, and the total amount changes at the rate `1 - x`. -/
theorem exponential_meanField (x : ℝ → Fin 1 → ℝ)
    (hx : ∀ t, x t = (0 : Fin 1 → ℝ) ᵥ* NormedSpace.exp ((t - 0) • A₁) +
      ∫ s in (0 : ℝ)..t, (1 : ℝ) • (α₁ ᵥ* NormedSpace.exp ((t - s) • A₁))) (t : ℝ) :
    HasDerivAt (fun s => x s 0) (1 - x t 0) t ∧
      HasDerivAt (fun s => ∑ j, x s j) (1 - x t 0) t := by
  obtain ⟨-, -, hphase, htotal⟩ := meanField_phaseType α₁ A₁ isValidPH_one (fun _ => 1)
    continuous_const 0 0 x hx
  refine ⟨(hphase t 0).congr_deriv ?_, (htotal t).congr_deriv ?_⟩
  · simp [α₁, A₁, phaseExitRates]
  · simp [A₁, phaseExitRates, dotProduct]

/-- The hypoexponential generator with rates `1` and `2`. -/
private def A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -2]

/-- Every individual enters the first phase. -/
private def α₂ : Fin 2 → ℝ := ![1, 0]

/-- The phase rates `1` and `2`. -/
private def rate₂ : Fin 2 → ℝ := ![1, 2]

private theorem isCoxian_two : IsCoxian α₂ A₂ rate₂ fun _ => 1 := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i => ?_, fun i hi => ?_⟩
  · fin_cases i <;> simp [α₂]
  · fin_cases i <;> fin_cases j <;> simp [A₂, rate₂]
  · fin_cases i <;> simp [rate₂]
  · exact ⟨one_pos, le_rfl⟩

/-- The hypoexponential dwell time with rates `1` and `2` gives the chain `x₁' = I - x₁`,
`x₂' = x₁ - 2 x₂`. -/
theorem hypoexponential_chain (I : ℝ → ℝ) (hI : Continuous I) (t₀ : ℝ) (x₀ : Fin 2 → ℝ)
    (x : ℝ → Fin 2 → ℝ)
    (hx : ∀ t, x t = x₀ ᵥ* NormedSpace.exp ((t - t₀) • A₂) +
      ∫ s in t₀..t, I s • (α₂ ᵥ* NormedSpace.exp ((t - s) • A₂))) (t : ℝ) :
    HasDerivAt (fun s => x s 0) (I t - x t 0) t ∧
      HasDerivAt (fun s => x s 1) (x t 0 - 2 * x t 1) t := by
  obtain ⟨h0, h1⟩ := meanField_hypoexponential α₂ A₂ rate₂ isCoxian_two I hI t₀ x₀ x hx
  refine ⟨(h0 t 0 rfl).congr_deriv ?_, (h1 t 0 1 rfl).congr_deriv ?_⟩
  · simp [rate₂]
  · simp [rate₂]

/-- Exits of rates `1` and `3` with routing probabilities `(1/2, 1/2)` and `(0, 1)` act as one
exit of rate `4` with routing probabilities `1/8` and `7/8`. -/
theorem competingExits_example (x : ℝ) :
    (∑ i, ![(1 : ℝ), 3] i * ![![1 / 2, 1 / 2], ![0, 1]] i 0 * x = 4 * (1 / 8) * x) ∧
      ∑ i, ![(1 : ℝ), 3] i * ![![1 / 2, 1 / 2], ![0, 1]] i 1 * x = 4 * (7 / 8) * x := by
  have h := (competingExits_flux ![(1 : ℝ), 3] ![![1 / 2, 1 / 2], ![0, 1]] (by norm_num)
    (fun i => by fin_cases i <;> norm_num) x).2
  refine ⟨(h 0).trans ?_, (h 1).trans ?_⟩ <;> norm_num [Fin.sum_univ_two]

end DomainsTest.Biology.PhaseTypeLinearChainTrick
