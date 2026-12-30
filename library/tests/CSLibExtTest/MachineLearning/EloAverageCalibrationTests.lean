/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.EloAverageCalibration

/-!
# Examples of Elo score averages and rating differences

* The chess scale `σ = 400 / log 10` with the step `K = 32`: the two-cycle has its `d` between `16`
  and `32`.
* A player who always wins, from equal ratings: after `n` games the difference lies between `0`
  and `σ log (1 + κ n)`, `κ = e^{2K/σ} - 1`.
* Draws only, from equal ratings: no rating moves.

The chess-scale example proves its numerical assumptions. The other two examples derive conclusions
under their stated parameters and equal initial ratings.
-/

namespace CSLibExtTest.EloAverageCalibration

open Cslib.MachineLearning.EloRating Real Finset

-- On the chess scale with step `32`, the two-cycle difference `d` lies between `16` and `32`.
example : ∃! d : ℝ, 0 < d ∧ 32 * sigmoid (d / (400 / log 10)) = d ∧ 16 < d ∧ d < 32 := by
  have hσ : (0 : ℝ) < 400 / log 10 := div_pos (by norm_num) (log_pos (by norm_num))
  obtain ⟨⟨d, ⟨hd, hfix⟩, huniq⟩, hall⟩ := two_cycle (ι := Fin 2) (by norm_num : (0 : ℝ) < 32) hσ
  obtain ⟨h1, h2, -⟩ := hall d hd hfix
  refine ⟨d, ⟨hd, hfix, by linarith, h2⟩, fun d' ⟨hd', hfix', _⟩ ↦ huniq d' ⟨hd', hfix'⟩⟩

-- A player who always wins, from equal ratings: after `n` games the difference lies between `0`
-- and `σ log (1 + κ n)`.
example {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (s₀ : EuclideanSpace ℝ (Fin 2)) (h₀ : s₀ 0 = s₀ 1)
    (n : ℕ) :
    let s := ratings K σ (fun _ ↦ ((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ 1) s₀
    0 ≤ s n 0 - s n 1 ∧ s n 0 - s n 1 ≤ σ * log (1 + (exp (2 * K / σ) - 1) * n) := by
  intro s
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨hup, -, -⟩ := two_players_average_calibration hK hσ h01 (fun _ ↦ 1)
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) s₀ n
  obtain ⟨hk, -⟩ := ratings_eq_add_score_sub_predicted K σ (fun _ ↦ ((0 : Fin 2), (1 : Fin 2)))
    (fun _ ↦ h01) (fun _ ↦ 1) s₀ n
  have h0 : s 0 0 - s 0 1 = 0 := by simp [s, ratings, h₀]
  simp only at hup
  rw [h0, zero_add, neg_zero, zero_div, exp_zero, mul_one] at hup
  refine ⟨?_, hup⟩
  have ha := hk 0
  have hb := hk 1
  simp only [playerScore, ite_true, h01, h01.symm, ite_false] at ha hb
  have hsum : 0 ≤ ∑ t ∈ range n,
      (1 - winProb σ (ratings K σ (fun _ ↦ ((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ 1) s₀ t) 0 1) :=
    sum_nonneg fun t _ ↦ by
      have := sigmoid_lt_one ((ratings K σ (fun _ ↦ ((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ 1) s₀ t 0
        - ratings K σ (fun _ ↦ ((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ 1) s₀ t 1) / σ)
      simp only [winProb]
      linarith
  have hb' : ∑ t ∈ range n, (1 - 1 -
      (1 - winProb σ (ratings K σ (fun _ ↦ ((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ 1) s₀ t) 0 1)) =
      -∑ t ∈ range n, (1 -
        winProb σ (ratings K σ (fun _ ↦ ((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ 1) s₀ t) 0 1) := by
    rw [← sum_neg_distrib]; congr 1; funext t; ring
  rw [hb'] at hb
  simp only [s]
  rw [ha, hb, h₀]
  nlinarith

-- Draws only, from equal ratings: no rating moves.
example (K σ : ℝ) (s₀ : EuclideanSpace ℝ (Fin 2)) (h₀ : s₀ 0 = s₀ 1) (t : ℕ) :
    ratings K σ (fun _ ↦ ((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ 1 / 2) s₀ t = s₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ratings, ih, resultUpdate, winProb, h₀, sub_self, zero_div, sigmoid_zero]
    norm_num

end CSLibExtTest.EloAverageCalibration
