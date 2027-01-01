/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.QLearningFiniteTime
import Mathlib.Tactic

/-!
# Tests for the finite-time bound for Q-learning

* One state without noise: with `γ = 1/2`, `T Q = 1 + Q / 2`, `Q* = 2`, `α = 1/2` and `Q₀ = 0`,
  the bound `(1 - (1 - γ) α) ‖Q₀ - Q*‖ = 3/2` after one step is attained.
* TD(0) along sampled next states for a fixed policy is another case of the recursion.
* Two states with noise: `T Q = Q / 2 + (1, -1)`, `Q* = 0`, `α = 1/2` and `Q₀ = (2, 2)` give
  `Q₁ = (2, 1)` and the bound `3/2 + 1 = 5/2`, with `‖P₁‖ = 1/2`.
-/

open Finset
open Cslib.MachineLearning.StochasticApproximation.QLearningFiniteTime

namespace CSLibExtTest.MachineLearning.StochasticApproximation.QLearningFiniteTime

-- One state without noise: the bound after one step is `3/2`, and it is attained.
example {Q P : ℕ → Unit → ℝ}
    (hQ : ∀ k, Q (k + 1) = (1 - 1 / 2 : ℝ) • Q k + (1 / 2 : ℝ) • fun _ => 1 + Q k () / 2)
    (hQ0 : Q 0 = 0) (hP : ∀ k, P k = 0) :
    ‖Q 1 - fun _ => 2‖ ≤ 3 / 2 ∧ ‖Q 1 - fun _ => 2‖ = 3 / 2 := by
  have hT : ∀ (k : ℕ) (Q' : Unit → ℝ), ‖(fun _ => 1 + Q' () / 2) - (fun _ : Unit => 1 + 2 / 2)‖ ≤
      1 / 2 * ‖Q' - fun _ => 2‖ := fun k Q' => by
    have e : ((fun _ => 1 + Q' () / 2) - fun _ : Unit => (1 + 2 / 2 : ℝ)) =
        (1 / 2 : ℝ) • (Q' - fun _ => 2) := by
      funext u
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h := norm_sub_le_of_norm_noise_le (γ := 1 / 2) (by norm_num) (by norm_num)
    (T := fun _ Q' _ => 1 + Q' () / 2) (Qs := fun _ => 2) hT
    (α := fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) hQ (hP 0)
    (fun k => by
      rw [hP, hP]
      funext u
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
      norm_num) (K := 1) (η := 0) (fun k _ => by rw [hP, norm_zero])
  have hQ1 : Q 1 - (fun _ => 2) = fun _ => -3 / 2 := by
    rw [hQ 0, hQ0]
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    norm_num
  have hn : ‖Q 1 - fun _ => 2‖ = 3 / 2 := by
    rw [hQ1, pi_norm_const, Real.norm_eq_abs]
    norm_num
  refine ⟨?_, hn⟩
  have h0 : ‖Q 0 - fun _ => 2‖ = 2 := by
    rw [hQ0, show (0 : Unit → ℝ) - (fun _ => 2) = fun _ => -2 by funext; simp, pi_norm_const,
      Real.norm_eq_abs]
    norm_num
  rw [h0] at h
  norm_num at h
  linarith

-- TD(0) along sampled next states `Y k s` for a fixed policy is another case of the recursion.
example {S : Type*} [Fintype S] {r : S → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {Y : ℕ → S → S} {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) {V P : ℕ → S → ℝ} {Vs : S → ℝ}
    (hV : ∀ k, V (k + 1) = (1 - α k) • V k + α k • fun s => r s + γ * V k (Y k s))
    (hP0 : P 0 = 0)
    (hP : ∀ k, P (k + 1) = (1 - α k) • P k + α k • ((fun s => r s + γ * Vs (Y k s)) - Vs))
    {K : ℕ} {η : ℝ} (hη : ∀ k ≤ K, ‖P k‖ ≤ η) :
    ‖V K - Vs‖ ≤ (∏ k ∈ range K, (1 - (1 - γ) * α k)) * ‖V 0 - Vs‖ + η / (1 - γ) := by
  refine norm_sub_le_of_norm_noise_le hγ0 hγ1 (T := fun k W s => r s + γ * W (Y k s))
    (fun k W => (pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))).2 fun s => ?_)
    hα hV hP0 hP hη
  have h := norm_le_pi_norm (W - Vs) (Y k s)
  rw [Pi.sub_apply, Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs, Pi.sub_apply, show r s + γ * W (Y k s) - (r s + γ * Vs (Y k s)) =
    γ * (W (Y k s) - Vs (Y k s)) by ring, abs_mul, abs_of_nonneg hγ0]
  exact mul_le_mul_of_nonneg_left h hγ0

-- Two states with noise: one step from `(2, 2)` gives `(2, 1)`, within the bound `5/2`.
example {Q P : ℕ → Fin 2 → ℝ}
    (hQ : ∀ k, Q (k + 1) = (1 - 1 / 2 : ℝ) • Q k + (1 / 2 : ℝ) • fun x => Q k x / 2 + ![1, -1] x)
    (hQ0 : Q 0 = fun _ => 2) (hP0 : P 0 = 0)
    (hP : ∀ k, P (k + 1) = (1 - 1 / 2 : ℝ) • P k + (1 / 2 : ℝ) • ((fun x => (0 : Fin 2 → ℝ) x / 2 +
      ![1, -1] x) - 0)) :
    Q 1 = ![2, 1] ∧ ‖Q 1 - 0‖ ≤ 5 / 2 := by
  have hQ1 : Q 1 = ![2, 1] := by
    rw [hQ 0, hQ0]
    funext x
    fin_cases x <;> simp <;> norm_num
  have hP1 : P 1 = ![1 / 2, -1 / 2] := by
    rw [hP 0, hP0]
    funext x
    fin_cases x
    · simp
    · simp
      norm_num
  have hT : ∀ (k : ℕ) (Q' : Fin 2 → ℝ), ‖(fun x => Q' x / 2 + ![1, -1] x) -
      (fun x => (0 : Fin 2 → ℝ) x / 2 + ![1, -1] x)‖ ≤ 1 / 2 * ‖Q' - 0‖ := fun k Q' => by
    have e : ((fun x => Q' x / 2 + ![1, -1] x) - fun x => (0 : Fin 2 → ℝ) x / 2 + ![1, -1] x) =
        (1 / 2 : ℝ) • (Q' - 0) := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hnP : ∀ k ≤ 1, ‖P k‖ ≤ 1 / 2 := by
    intro k hk
    interval_cases k
    · rw [hP0, norm_zero]
      norm_num
    · rw [hP1]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun x => ?_
      fin_cases x <;> simp
  have h := norm_sub_le_of_norm_noise_le (γ := 1 / 2) (by norm_num) (by norm_num)
    (T := fun _ Q' x => Q' x / 2 + ![1, -1] x) (Qs := 0) hT
    (α := fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) hQ hP0 hP (K := 1) hnP
  have h0 : ‖Q 0 - 0‖ = 2 := by
    rw [hQ0, sub_zero, pi_norm_const, Real.norm_eq_abs]
    norm_num
  refine ⟨hQ1, h.trans (le_of_eq ?_)⟩
  rw [h0]
  norm_num

end CSLibExtTest.MachineLearning.StochasticApproximation.QLearningFiniteTime
