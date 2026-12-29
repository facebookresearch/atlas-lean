/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ScoreGradientTimeStep
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic

/-!
# Tests for policy gradients when decisions are taken more and more often

* The example of two actions of probability `1/2` with velocity and score `+1` and `-1`, `T = c = 1`
  and `d = 0`: the score-function estimate has mean `1` and variance `b² n + 2 - 2/n`, the local
  estimate has mean `1` and variance `0`; for `b = 1/10` and `n = 1000` the variance is `11.998`,
  against `1.998` for `b = 0`.
* One decision (`n = 1`), the exact baseline `b = J` and the reward without drift (`c = 0`).
* Growth, positivity of the limit and the best baseline on the example.
* The scores `±1` are the derivatives of `log p_θ` for the family `(σ(2θ), 1 - σ(2θ))` at `θ = 0`,
  and the derivative of the mean reward there is `1`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ScoreGradientTimeStep

open Cslib.Algorithms.Lean.MarkovDecision.ScoreGradientTimeStep
open MathlibExt.Probability.FiniteProbability Filter Topology

/-! ### The example -/

-- The law with probability `1/2` on each of two actions.
noncomputable def half : Bool → ℝ := fun _ ↦ 1 / 2

-- Velocity and score `1` for `true` and `-1` for `false`.
noncomputable def sgn : Bool → ℝ := fun b ↦ if b then 1 else -1

theorem half_sum : ∑ a, half a = 1 := by
  simp only [half, Fintype.sum_bool]
  norm_num

theorem half_score : ∑ a, half a * sgn a = 0 := by
  simp only [half, sgn, Fintype.sum_bool]
  norm_num

-- `means_of_estimates`, items 1 and 2, on the example: both means are `c T g = 1`.
example (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    expectation (fun ω : Fin n → Bool ↦ ∏ k, half (ω k)) (scoreEstimate 1 1 0 b sgn sgn n) = 1 ∧
      expectation (fun ω : Fin n → Bool ↦ ∏ k, half (ω k)) (localEstimate 1 1 half sgn sgn n) =
        1 := by
  obtain ⟨h1, h2⟩ := means_of_estimates half_sum half_score 1 1 0 sgn hn
  rw [h1 b, h2]
  simp only [half, sgn, Fintype.sum_bool]
  norm_num

-- `variance_of_score_estimate` on the example: the variance is `b² n + 2 - 2/n`.
theorem example_variance (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    variance (fun ω : Fin n → Bool ↦ ∏ k, half (ω k)) (scoreEstimate 1 1 0 b sgn sgn n) =
      b ^ 2 * n + 2 - 2 / n := by
  have h := variance_of_score_estimate half_sum half_score 1 1 0 b sgn hn
  dsimp only at h
  rw [h]
  simp only [half, sgn, Fintype.sum_bool]
  norm_num
  ring

-- With the baseline `1/10` and `1000` decisions the variance is `11.998`.
example : variance (fun ω : Fin 1000 → Bool ↦ ∏ k, half (ω k))
    (scoreEstimate 1 1 0 (1 / 10) sgn sgn 1000) = 11998 / 1000 := by
  rw [example_variance _ (by norm_num)]
  norm_num

-- With the baseline `0` and `1000` decisions the variance is `1.998`.
example : variance (fun ω : Fin 1000 → Bool ↦ ∏ k, half (ω k))
    (scoreEstimate 1 1 0 0 sgn sgn 1000) = 1998 / 1000 := by
  rw [example_variance _ (by norm_num)]
  norm_num

-- `variance_of_local_estimate`, item 1, on the example: the local estimate has variance `0`.
example {n : ℕ} (hn : n ≠ 0) :
    variance (fun ω : Fin n → Bool ↦ ∏ k, half (ω k)) (localEstimate 1 1 half sgn sgn n) = 0 := by
  rw [(variance_of_local_estimate half_sum half_score 1 1 sgn).1 n hn]
  simp only [half, sgn, Fintype.sum_bool]
  norm_num

-- `variance_of_local_estimate`, item 2, on the example.
example : Tendsto (fun n : ℕ ↦ variance (fun ω : Fin n → Bool ↦ ∏ k, half (ω k))
    (localEstimate 1 1 half sgn sgn n)) atTop (𝓝 0) :=
  (variance_of_local_estimate half_sum half_score 1 1 sgn).2

/-! ### Degenerate cases -/

-- One decision: the variance is `(J - b)² I + 2 (J - b) c T m₃ + c² T² (m₄ - g²)`.
example {A : Type*} [Fintype A] {p ψ : A → ℝ} (hp : ∑ a, p a = 1) (hψ : ∑ a, p a * ψ a = 0)
    (T c d b : ℝ) (v : A → ℝ) :
    variance (fun ω : Fin 1 → A ↦ ∏ k, p (ω k)) (scoreEstimate T c d b v ψ 1) =
      (c * T * ∑ a, p a * v a + d - b) ^ 2 * ∑ a, p a * ψ a ^ 2 +
        2 * (c * T * ∑ a, p a * v a + d - b) * (c * T) *
          ∑ a, p a * (v a - ∑ a, p a * v a) * ψ a ^ 2 +
        (c * T) ^ 2 * (∑ a, p a * (v a - ∑ a, p a * v a) ^ 2 * ψ a ^ 2 -
          (∑ a, p a * v a * ψ a) ^ 2) := by
  have h := variance_of_score_estimate hp hψ T c d b v one_ne_zero
  dsimp only at h
  rw [h]
  norm_num

-- No drift (`c = 0`): the variance is `n (d - b)² I`.
example {A : Type*} [Fintype A] {p ψ : A → ℝ} (hp : ∑ a, p a = 1) (hψ : ∑ a, p a * ψ a = 0)
    (T d b : ℝ) (v : A → ℝ) {n : ℕ} (hn : n ≠ 0) :
    variance (fun ω : Fin n → A ↦ ∏ k, p (ω k)) (scoreEstimate T 0 d b v ψ n) =
      n * (d - b) ^ 2 * ∑ a, p a * ψ a ^ 2 := by
  have h := variance_of_score_estimate hp hψ T 0 d b v hn
  dsimp only at h
  rw [h]
  ring

-- The exact baseline on the example (`b = J = 0`): `variance_growth`, item 3, gives the limit `2`.
example : Tendsto (fun n : ℕ ↦ variance (fun ω : Fin n → Bool ↦ ∏ k, half (ω k))
    (scoreEstimate 1 1 0 0 sgn sgn n)) atTop (𝓝 2) := by
  have h := (variance_growth half_sum half_score 1 1 0 0 sgn).2.2.1
  have hJ : (0 : ℝ) = 1 * 1 * ∑ a, half a * sgn a + 0 := by rw [half_score]; ring
  have h2 := h hJ
  have e : (1 * 1 : ℝ) ^ 2 * ((∑ a, half a * (sgn a - ∑ a, half a * sgn a) ^ 2) *
      ∑ a, half a * sgn a ^ 2 + (∑ a, half a * sgn a * sgn a) ^ 2) = 2 := by
    simp only [half, sgn, Fintype.sum_bool]
    norm_num
  rwa [e] at h2

/-! ### Growth, positivity and the best baseline on the example -/

-- `variance_growth`, items 1, 2 and 4, on the example with the baseline `1/10`.
example : Tendsto (fun n : ℕ ↦ variance (fun ω : Fin n → Bool ↦ ∏ k, half (ω k))
      (scoreEstimate 1 1 0 (1 / 10) sgn sgn n) / n) atTop (𝓝 (1 / 100)) ∧
    Tendsto (fun n : ℕ ↦ variance (fun ω : Fin n → Bool ↦ ∏ k, half (ω k))
      (scoreEstimate 1 1 0 (1 / 10) sgn sgn n)) atTop atTop ∧
    (0 : ℝ) < (1 * 1) ^ 2 * ((∑ a, half a * (sgn a - ∑ a, half a * sgn a) ^ 2) *
      ∑ a, half a * sgn a ^ 2 + (∑ a, half a * sgn a * sgn a) ^ 2) := by
  obtain ⟨h1, h2, -, h4⟩ := variance_growth half_sum half_score 1 1 0 (1 / 10) sgn
  have hJ : 1 * 1 * ∑ a, half a * sgn a + 0 = 0 := by rw [half_score]; ring
  have hI : ∑ a, half a * sgn a ^ 2 = 1 := by
    simp only [half, sgn, Fintype.sum_bool]
    norm_num
  have hs : ∑ a, half a * (sgn a - ∑ a, half a * sgn a) ^ 2 = 1 := by
    simp only [half, sgn, Fintype.sum_bool]
    norm_num
  dsimp only at h1 h2 h4
  refine ⟨?_, h2 (by rw [hJ]; norm_num) (by rw [hI]; norm_num),
    h4 (by norm_num) (by rw [hs]; norm_num) (by rw [hI]; norm_num)⟩
  rw [hJ, hI] at h1
  convert h1 using 2
  norm_num

-- `best_baseline` on the example: `m₃ = 0`, so the best baseline is `J = 0` for every `n ≥ 1`.
example {n : ℕ} (hn : n ≠ 0) :
    IsMinOn (fun b ↦ variance (fun ω : Fin n → Bool ↦ ∏ k, half (ω k))
      (scoreEstimate 1 1 0 b sgn sgn n)) Set.univ 0 := by
  have hI : (0 : ℝ) < ∑ a, half a * sgn a ^ 2 := by
    simp only [half, sgn, Fintype.sum_bool]
    norm_num
  have h := (best_baseline half_sum half_score 1 1 0 sgn hI).1 n hn 0
  rw [h]
  simp only [half, sgn, Fintype.sum_bool]
  norm_num

-- `best_baseline`, item 2, on the example.
example : Tendsto (fun n : ℕ ↦ 1 * 1 * ∑ a, half a * sgn a + 0 +
    (1 * 1 * ∑ a, half a * (sgn a - ∑ a, half a * sgn a) * sgn a ^ 2) /
      (n * ∑ a, half a * sgn a ^ 2)) atTop (𝓝 (1 * 1 * ∑ a, half a * sgn a + 0)) := by
  have hI : (0 : ℝ) < ∑ a, half a * sgn a ^ 2 := by
    simp only [half, sgn, Fintype.sum_bool]
    norm_num
  exact (best_baseline half_sum half_score 1 1 0 sgn hI).2

/-! ### The scores are derivatives of `log p_θ` -/

-- The family of laws `(σ(2θ), 1 - σ(2θ))` on two actions.
noncomputable def family (θ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then Real.sigmoid (2 * θ)
    else 1 - Real.sigmoid (2 * θ))) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (Real.sigmoid_pos _).le (sub_nonneg.2 (Real.sigmoid_lt_one _).le)]
    simp)

theorem family_toReal (θ : ℝ) (b : Bool) :
    (family θ b).toReal = if b then Real.sigmoid (2 * θ) else 1 - Real.sigmoid (2 * θ) := by
  rw [family, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  cases b
  · simpa using (Real.sigmoid_lt_one _).le
  · simpa using (Real.sigmoid_pos _).le

theorem hasDerivAt_sigmoid_two_mul (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sigmoid (2 * t))
      (Real.sigmoid (2 * θ) * (1 - Real.sigmoid (2 * θ)) * 2) θ := by
  have h := (Real.hasDerivAt_sigmoid (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
  exact h.congr_deriv (by ring)

-- The derivatives of `log p_θ(true)` and `log p_θ(false)` at `θ = 0` are `1` and `-1`.
theorem family_score (b : Bool) :
    deriv (fun t ↦ Real.log (family t b).toReal) 0 = sgn b := by
  simp only [family_toReal]
  cases b
  · have h := ((hasDerivAt_sigmoid_two_mul 0).const_sub 1).log (by
      simp [Real.sigmoid_zero]; norm_num)
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h.deriv]
    simp [sgn, Real.sigmoid_zero]
    norm_num
  · have h := (hasDerivAt_sigmoid_two_mul 0).log (Real.sigmoid_pos _).ne'
    simp only [↓reduceIte]
    rw [h.deriv]
    simp [sgn, Real.sigmoid_zero]
    norm_num

-- `derivative_of_mean_reward` for this family at `θ = 0`: the scores have mean zero and the mean
-- reward `σ(2θ) - (1 - σ(2θ))` has the derivative `c T g = 1`.
example : ∑ a, (family 0 a).toReal * sgn a = 0 ∧
    HasDerivAt (fun θ ↦ 1 * 1 * ∑ a, (family θ a).toReal * sgn a + 0) 1 0 := by
  have hpos : ∀ a, 0 < family 0 a := fun a ↦ by
    rw [family, PMF.ofFintype_apply, ENNReal.ofReal_pos]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_pos]
      exact Real.sigmoid_lt_one _
    · simp
  have hdiff : ∀ a, DifferentiableAt ℝ (fun θ' ↦ (family θ' a).toReal) 0 := fun a ↦ by
    simp only [family_toReal]
    cases a
    · exact ((hasDerivAt_sigmoid_two_mul 0).const_sub 1).differentiableAt
    · exact (hasDerivAt_sigmoid_two_mul 0).differentiableAt
  obtain ⟨h1, h2⟩ := derivative_of_mean_reward family hpos hdiff 1 1 0 sgn
  simp only [family_score] at h1 h2
  refine ⟨h1, ?_⟩
  convert h2 using 1
  simp only [family_toReal, sgn, Fintype.sum_bool]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.ScoreGradientTimeStep
