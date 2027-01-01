/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.InterpolationQLearning
import Mathlib.Tactic

/-!
# Tests for Q-learning with interpolation weights

* Tabular case: with `I = S` and `w s j = 1` if `s = j` and `0` otherwise, the fixed point is
  `Q*`, so Q-learning with pairs sampled from a law of positive weights converges to `Q*`.
* State aggregation: if every weight is `0` or `1` and `‖Q* - Q_θ‖ ≤ η` for some `θ`, the limit
  satisfies `‖Q_{θ*} - Q*‖ ≤ 2 η / (1 - γ)`.
* Exact limit: two states that keep their state, rewards `0` and `1`, one action, one cell,
  uniform sampling and `γ = 1/2`: the fixed point is `θ* = 1`, the value of the aggregated state
  `r̄ / (1 - γ)` with the mean reward `r̄ = 1/2`.
-/

open MeasureTheory Filter Topology Finset
open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.MachineLearning.StochasticApproximation.InterpolationQLearning

namespace CSLibExtTest.MachineLearning.StochasticApproximation.InterpolationQLearning

variable {Ω S A I : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq A]
  [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A]

omit [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
-- Tabular weights: the fixed point is `Q*`.
private theorem tabular_fixedPoint {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {ρ : S × A → ℝ} (hρ : ∀ p, 0 < ρ p) :
    interpProj ρ (fun s j : S => if s = j then (1 : ℝ) else 0)
      (qBellman M γ (interpQ (fun s j : S => if s = j then (1 : ℝ) else 0)
        (optimalQ M γ hM hγ0 hγ1))) = optimalQ M γ hM hγ0 hγ1 := by
  have hL : interpQ (fun s j : S => if s = j then (1 : ℝ) else 0) (optimalQ M γ hM hγ0 hγ1) =
      optimalQ M γ hM hγ0 hγ1 := by
    funext p
    simp [interpQ]
  rw [hL, qBellman_optimalQ hM hγ0 hγ1]
  funext q
  simp only [interpProj, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true]
  exact mul_div_cancel_left₀ _ (hρ _).ne'

-- Tabular weights give Q-learning with sampled pairs, which converges to `Q*`.
example {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ρ : S × A → ℝ} (hρ : ∀ p, 0 < ρ p) {st : ℕ → Ω → S} {at' : ℕ → Ω → A} {sn : ℕ → Ω → S}
    {α : S × A → ℕ → Ω → ℝ} {Q : ℕ → Ω → S × A → ℝ} {C : ℝ}
    (hQ : ∀ t ω j a, Q (t + 1) ω (j, a) = if a = at' t ω then
      Q t ω (j, a) + α (j, a) t ω * (if st t ω = j then 1 else 0) *
        (M.reward (st t ω) a + γ * qMax (interpQ (fun s j : S => if s = j then (1 : ℝ) else 0)
          (Q t ω)) (sn t ω) - Q t ω (j, a))
      else Q t ω (j, a))
    (hQ0 : Measurable[ℱ 0] (Q 0)) (hst : ∀ t, Measurable[ℱ (t + 1)] (st t))
    (hat : ∀ t, Measurable[ℱ (t + 1)] (at' t)) (hsn : ∀ t, Measurable[ℱ (t + 1)] (sn t))
    (hα : ∀ q t, Measurable[ℱ t] (α q t))
    (hlaw : ∀ t s a y, μ[{ω | st t ω = s ∧ at' t ω = a ∧ sn t ω = y}.indicator
      (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ => ρ (s, a) * M.prob s a y)
    (hα01 : ∀ᵐ ω ∂μ, ∀ q t, α q t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ q, Tendsto (fun n => ∑ t ∈ range n, α q t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ q n, ∑ t ∈ range n, α q t ω ^ 2 ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => Q t ω) atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) := by
  refine ae_tendsto_interpQLearning (w := fun s j : S => if s = j then (1 : ℝ) else 0) hM hγ0
    hγ1 (fun s j => by split_ifs <;> norm_num) (fun s => by simp) (fun j a => ?_) hQ hQ0 hst
    hat hsn hα hlaw hα01 hα_div hα_sq (tabular_fixedPoint hM hγ0 hγ1 hρ)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  exact hρ _

-- State aggregation: if the parameters `θ` represent `Q*` within `η`, the limit is within
-- `2 η / (1 - γ)` of `Q*`.
example [Nonempty S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {w : S → I → ℝ} (hw01 : ∀ s j, w s j = 0 ∨ w s j = 1) (hw1 : ∀ s, ∑ j, w s j = 1)
    {ρ : S × A → ℝ} (hρ : ∀ p, 0 ≤ ρ p) (hm : ∀ j a, 0 < ∑ s, ρ (s, a) * w s j)
    {θ : I × A → ℝ} {η : ℝ} (hη : ∀ p, |optimalQ M γ hM hγ0 hγ1 p - interpQ w θ p| ≤ η)
    {θstar : I × A → ℝ} (hfix : interpProj ρ w (qBellman M γ (interpQ w θstar)) = θstar) :
    dist (interpQ w θstar) (optimalQ M γ hM hγ0 hγ1) ≤ 2 * η / (1 - γ) := by
  classical
  have hw0 : ∀ s j, 0 ≤ w s j := fun s j => by rcases hw01 s j with h | h <;> rw [h]; norm_num
  -- in a cell, the parameters give the value of the cell
  have hcell : ∀ s j a, 0 < w s j → interpQ w θ (s, a) = θ (j, a) := by
    intro s j a hpos
    have hj : w s j = 1 := (hw01 s j).resolve_left hpos.ne'
    unfold interpQ
    rw [sum_eq_single j]
    · rw [hj, one_mul]
    · intro k _ hk
      rcases hw01 s k with h | h
      · rw [h, zero_mul]
      · exfalso
        have hle := sum_le_sum_of_subset_of_nonneg (subset_univ {j, k})
          (fun i _ _ => hw0 s i)
        rw [sum_pair (Ne.symm hk), hj, h, hw1] at hle
        norm_num at hle
    · simp
  refine ((dist_interpQ_fixedPoint_optimalQ_le hM hγ0 hγ1 hw0 hw1 hρ).2.2 θstar hfix).2
    inferInstance hm (2 * η) fun s s' a j hs hs' => ?_
  have h1 := hη (s, a)
  have h2 := hη (s', a)
  rw [hcell s j a hs] at h1
  rw [hcell s' j a hs'] at h2
  have := abs_sub_le (optimalQ M γ hM hγ0 hγ1 (s, a)) (θ (j, a)) (optimalQ M γ hM hγ0 hγ1 (s', a))
  rw [abs_sub_comm (θ (j, a))] at this
  linarith

-- Two states that keep their state, rewards `0` and `1`, one action and one cell.
private def stay : MDP (Fin 2) Unit ℝ :=
  ⟨fun s _ => if s = 1 then 1 else 0, fun s _ y => if y = s then 1 else 0⟩

-- With uniform sampling and `γ = 1/2`, the fixed point is `θ* = 1`.
example : interpProj (fun _ : Fin 2 × Unit => (1 / 2 : ℝ)) (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ))
    (qBellman stay (1 / 2) (interpQ (fun (_ : Fin 2) (_ : Unit) => (1 : ℝ))
      (fun _ : Unit × Unit => (1 : ℝ)))) = fun _ : Unit × Unit => 1 := by
  funext q
  simp [interpProj, qBellman, qValue, qMax, interpQ, Fin.sum_univ_two, stay]
  norm_num

end CSLibExtTest.MachineLearning.StochasticApproximation.InterpolationQLearning
