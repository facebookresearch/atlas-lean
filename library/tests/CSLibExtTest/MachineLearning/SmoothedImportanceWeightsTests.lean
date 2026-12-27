/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SmoothedImportanceWeights

/-!
# Choosing a policy from old data with smoothed weights: examples

* The policy equal to the logging policy (weights `1`): the mean of the estimate is the value
  divided by `1 + γ`.
* Two answers with the logging policy `(1/2, 1/2)`, the policy `(1, 0)` and the rewards `(1, 1/2)`:
  the mean of the estimate is `1/(1 + 2γ)`, between `1 - 2γ` and `1`.
* One answer: the estimate is seldom much too high.
* The choice between two policies by a concrete rule: with 200 draws, `γ = 1/20` and `δ = 1/4`, the
  better one is chosen with probability at least `1/2`.
* Without smoothing, with two draws: the wrong order has probability exactly `1/4`.
-/

namespace CSLibExtTest.MachineLearning.SmoothedImportanceWeights

open Finset MathlibExt.Probability.FiniteProbability Cslib.MachineLearning

-- The logging policy `(1/2, 1/2)`.
private noncomputable def μ₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- The logging policy charges both answers and sums to `1`.
private theorem μ₂_pos (y : Fin 2) : 0 < μ₂ y := by
  fin_cases y <;> norm_num [μ₂]

-- The logging policy sums to `1`.
private theorem μ₂_sum : ∑ y, μ₂ y = 1 := by
  norm_num [μ₂, Fin.sum_univ_two]

-- The rewards `(1, 1/2)`.
private noncomputable def r₂ : Fin 2 → ℝ := ![1, 1 / 2]

-- The rewards lie in `[0, 1]`.
private theorem r₂_mem (y : Fin 2) : 0 ≤ r₂ y ∧ r₂ y ≤ 1 := by
  fin_cases y <;> norm_num [r₂]

/-! ### The policy equal to the logging policy -/

-- With weights `1`, the mean of the estimate with `γ = 1` and three draws is `3/8`, the value
-- `3/4` divided by `2`.
example : expectation (fun ys : Fin 3 → Fin 2 ↦ ∏ i, μ₂ (ys i)) (smoothedEstimate 1 μ₂ μ₂ r₂) =
    3 / 8 := by
  rw [(smoothedEstimate_mean (by norm_num) 1 μ₂_pos μ₂_sum μ₂ r₂).1]
  norm_num [μ₂, r₂, Fin.sum_univ_two]

/-! ### Two answers -/

-- The mean of the estimate of the policy `(1, 0)` is `1/(1 + 2γ)`, for `γ ≥ 0`.
example (γ : ℝ) (hγ : 0 ≤ γ) :
    expectation (fun ys : Fin 2 → Fin 2 ↦ ∏ i, μ₂ (ys i)) (smoothedEstimate γ μ₂ ![1, 0] r₂) =
      1 / (1 + 2 * γ) := by
  rw [(smoothedEstimate_mean (by norm_num) γ μ₂_pos μ₂_sum ![1, 0] r₂).1]
  have : (1 : ℝ) + 2 * γ ≠ 0 := by linarith
  simp [μ₂, r₂, Fin.sum_univ_two]
  field_simp

-- Its bounds: `1 - 2γ ≤ 1/(1 + 2γ) ≤ 1`, with value `1` and coverage `2`.
example (γ : ℝ) (hγ : 0 ≤ γ) :
    1 - γ * 2 ≤ expectation (fun ys : Fin 2 → Fin 2 ↦ ∏ i, μ₂ (ys i))
      (smoothedEstimate γ μ₂ ![1, 0] r₂) ∧
    expectation (fun ys : Fin 2 → Fin 2 ↦ ∏ i, μ₂ (ys i)) (smoothedEstimate γ μ₂ ![1, 0] r₂) ≤
      1 := by
  have h := (smoothedEstimate_mean (n := 2) (by norm_num) γ μ₂_pos μ₂_sum ![1, 0] r₂).2
    (fun y ↦ by fin_cases y <;> norm_num) r₂_mem hγ
  have hV : ∑ y, (![1, 0] : Fin 2 → ℝ) y * r₂ y = 1 := by simp [r₂, Fin.sum_univ_two]
  have hM : ∑ y, (![1, 0] : Fin 2 → ℝ) y ^ 2 / μ₂ y = 2 := by
    simp [μ₂, Fin.sum_univ_two]
  rw [hV, hM] at h
  exact h

/-! ### One answer -/

-- With one answer, the estimate exceeds `1 + log 2/(2 · 1 · 3)` with probability at most `1/2`.
example : prob (fun ys : Fin 3 → Unit ↦ ∏ i, (fun _ : Unit ↦ (1 : ℝ)) (ys i))
    (univ.filter fun ys ↦ ∑ y, (fun _ : Unit ↦ (1 : ℝ)) y * (fun _ : Unit ↦ (1 : ℝ)) y +
      Real.log (1 / (1 / 2)) / (2 * 1 * (3 : ℕ)) ≤
      smoothedEstimate 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ys) ≤ 1 / 2 :=
  smoothedEstimate_rarely_above (by norm_num) one_pos (by norm_num) (fun _ ↦ one_pos)
    (by simp) (fun _ ↦ zero_le_one) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)

/-! ### Choosing between two policies -/

-- The two candidates `(1, 0)` and `(0, 1)`.
private noncomputable def cand : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

-- The rule that chooses the candidate with the larger estimate, the first one in case of a tie.
private noncomputable def rule {n : ℕ} (ys : Fin n → Fin 2) : Fin 2 :=
  if smoothedEstimate (1 / 20) μ₂ (cand 1) r₂ ys ≤ smoothedEstimate (1 / 20) μ₂ (cand 0) r₂ ys
  then 0 else 1

-- The rule chooses a largest estimate.
private theorem rule_spec {n : ℕ} (ys : Fin n → Fin 2) (k : Fin 2) :
    smoothedEstimate (1 / 20) μ₂ (cand k) r₂ ys ≤
      smoothedEstimate (1 / 20) μ₂ (cand (rule ys)) r₂ ys := by
  unfold rule
  fin_cases k <;> split_ifs with h <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

-- With `n = 200` draws, `γ = 1/20` and `δ = 1/4`, the loss is less than `1/2` with probability at
-- least `1/2`, and then the better policy, the first one, is chosen.
example {n : ℕ} (hn : n = 200) : 1 / 2 ≤ prob (fun ys : Fin n → Fin 2 ↦ ∏ i, μ₂ (ys i))
    (univ.filter fun ys ↦ rule ys = 0) := by
  have h := smoothedEstimate_choice (n := n) (γ := 1 / 20) (δ := 1 / 4) (by omega)
    (by norm_num) (by norm_num) μ₂_pos μ₂_sum r₂_mem cand
    (fun k y ↦ by fin_cases k <;> fin_cases y <;> simp [cand]) rule rule_spec 0
  refine le_trans (by norm_num) (h.trans ?_)
  refine sum_le_sum_of_subset_of_nonneg (fun ys hys ↦ ?_)
    fun ys _ _ ↦ prod_nonneg fun i _ ↦ (μ₂_pos _).le
  rw [mem_filter] at hys ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hne
  have h1 : rule ys = 1 := Fin.eq_one_of_ne_zero _ hne
  have hV0 : ∑ y, cand 0 y * r₂ y = 1 := by simp [cand, r₂, Fin.sum_univ_two]
  have hV1 : ∑ y, cand 1 y * r₂ y = 1 / 2 := by simp [cand, r₂, Fin.sum_univ_two]
  have hM : ∑ y, cand 0 y ^ 2 / μ₂ y = 2 := by simp [cand, μ₂, Fin.sum_univ_two]
  have h4 : Real.log (1 / (1 / 4)) = 2 * Real.log 2 := by
    rw [show (1 / (1 / 4) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log ((2 : ℕ) / (1 / 4)) = 3 * Real.log 2 := by
    rw [show ((2 : ℕ) / (1 / 4) : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hbound := hys.2
  rw [h1, hV0, hV1, hM, h4, h8] at hbound
  rw [hn] at hbound
  have hs : √(2 * 2 * (2 * Real.log 2) / (200 : ℕ)) ≤ 1 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    push_cast
    linarith
  push_cast at hbound hs
  linarith

/-! ### Without smoothing -/

-- With two draws, the wrong order has probability exactly `1/4`.
example : prob (fun ys : Fin 2 → Fin 2 ↦ ∏ i, ![1 - 1 / ((2 : ℕ) : ℝ), 1 / (2 : ℕ)] (ys i))
    (univ.filter fun ys ↦
      smoothedEstimate 0 ![1 - 1 / ((2 : ℕ) : ℝ), 1 / (2 : ℕ)] ![1, 0] ![1, 1 / 2] ys <
        smoothedEstimate 0 ![1 - 1 / ((2 : ℕ) : ℝ), 1 / (2 : ℕ)] ![0, 1] ![1, 1 / 2] ys) =
      1 / 4 := by
  rw [(unsmoothedEstimate_wrong_order (le_refl 2)).2.1]
  norm_num

end CSLibExtTest.MachineLearning.SmoothedImportanceWeights
