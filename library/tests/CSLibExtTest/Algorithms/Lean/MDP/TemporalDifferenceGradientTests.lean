/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.TemporalDifferenceGradient
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Tests for the expected temporal-difference update as a gradient

* A two-state chain with weights `(1/3, 2/3)` and rows `(1/2, 1/2)` and `(1/4, 3/4)` is reversible
  but not symmetric. With reward `(1, 0)`, discount `1/2` and the nonlinear family
  `θ ↦ (θ, θ²)`, the expected update is the derivative of a function of `θ`, and minus the
  derivative of the energy of `v_θ - V` for the solution `V = (10/7, 2/7)` of `V = r + P V / 2`.
  The energy of `f` is at least `¼ ∑ μ f²`.
* For the 3-cycle `s ↦ s + 1` with uniform weights, the tabular update is not the derivative of
  any function.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.TemporalDifferenceGradient

open Cslib.Algorithms.Lean.MarkovDecision.TemporalDifferenceGradient ProbabilityTheory

/-- The weights `(1/3, 2/3)`. -/
noncomputable def μ2 : Fin 2 → ℝ := ![1 / 3, 2 / 3]

/-- The transition matrix with rows `(1/2, 1/2)` and `(1/4, 3/4)`. -/
noncomputable def P2 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 4, 3 / 4]

/-- The reward `(1, 0)`. -/
def r2 : Fin 2 → ℝ := ![1, 0]

/-- The values `(10/7, 2/7)`. -/
noncomputable def V2 : Fin 2 → ℝ := ![10 / 7, 2 / 7]

/-- The nonlinear family `θ ↦ (θ, θ²)`. -/
def v2 (θ : ℝ) : Fin 2 → ℝ := ![θ, θ ^ 2]

theorem isDetailedBalance_P2 : IsDetailedBalance μ2 P2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [μ2, P2]

theorem rows_P2 (s : Fin 2) : ∑ s', P2 s s' = 1 := by
  fin_cases s <;> norm_num [P2, Fin.sum_univ_two]

theorem tdError_V2 (s : Fin 2) : tdError r2 P2 (1 / 2) V2 s = 0 := by
  fin_cases s <;> norm_num [tdError, r2, P2, V2, Fin.sum_univ_two]

theorem differentiableAt_v2 (θ : ℝ) (s : Fin 2) : DifferentiableAt ℝ (fun θ => v2 θ s) θ := by
  fin_cases s
  · simp [v2]
  · simp only [v2, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop

example : ∃ F : ℝ → ℝ, ∀ θ, HasFDerivAt F
    (∑ s, (μ2 s * tdError r2 P2 (1 / 2) (v2 θ) s) • fderiv ℝ (fun θ => v2 θ s) θ) θ := by
  obtain ⟨F, hF⟩ :=
    (tdUpdate_isGradient_spec μ2 r2 P2 (1 / 2)).1 isDetailedBalance_P2 ℝ v2
  exact ⟨F, fun θ => hF θ (differentiableAt_v2 θ)⟩

example (θ : ℝ) : HasFDerivAt (fun θ => tdEnergy μ2 P2 (1 / 2) fun s => v2 θ s - V2 s)
    (-∑ s, (μ2 s * tdError r2 P2 (1 / 2) (v2 θ) s) • fderiv ℝ (fun θ => v2 θ s) θ) θ :=
  ((tdEnergy_spec μ2 r2 P2 (1 / 2) V2 isDetailedBalance_P2).1 tdError_V2).1 ℝ v2 θ
    (differentiableAt_v2 θ)

-- On this chain the energy is at least a quarter of the weighted square norm.
example (f : Fin 2 → ℝ) : 1 / 2 * (1 - 1 / 2) * ∑ s, μ2 s * f s ^ 2 ≤ tdEnergy μ2 P2 (1 / 2) f :=
  ((tdEnergy_spec.{0, 0} μ2 r2 P2 (1 / 2) V2 isDetailedBalance_P2).2 rows_P2 f).2
    (fun s => by fin_cases s <;> norm_num [μ2])
    (fun s s' => by fin_cases s <;> fin_cases s' <;> norm_num [P2]) (by norm_num)

/-- The uniform weights on three states. -/
def μ3 : Fin 3 → ℝ := fun _ => 1

/-- The 3-cycle `s ↦ s + 1`. -/
def cycle : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun s s' => if s' = s + 1 then 1 else 0

example : ¬ ∃ F : (Fin 3 → ℝ) → ℝ, ∀ θ, HasFDerivAt F
    (∑ s, (μ3 s * tdError 0 cycle (1 / 2) θ s) • ContinuousLinearMap.proj (R := ℝ) s) θ := by
  intro h
  have := (tdUpdate_isGradient_spec μ3 0 cycle (1 / 2)).2.2 (by norm_num) h 0 1
  norm_num [μ3, cycle] at this

end CSLibExtTest.Algorithms.Lean.MDP.TemporalDifferenceGradient
