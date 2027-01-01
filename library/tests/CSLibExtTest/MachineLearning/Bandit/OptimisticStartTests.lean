/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.OptimisticStart

/-!
# Exploring by starting too high: examples

* One arm: a policy that always plays it has no regret.
* Two arms with the rewards `1/2` and `1`, the start `2` and the step `1/2`: the worse arm is played
  at most twice, and exactly twice over a long horizon, since `1/2 + (1/2)^2 * 3/2 ≤ 1 <
  1/2 + (1/2) * 3/2`.
* Equal rewards: no regret.
* Averages with the same rewards and start: at most `⌈2⌉ = 2` plays of the worse arm.
* Starting at `0` with the worse arm first: the regret over `n` rounds is `n / 2`.
* Noise: a first reward `0` of the arm paying `0` or `1` stops it after one play, with probability
  `1/4` for a measure that gives this first reward probability `1/4`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.OptimisticStart

open Finset Filter Topology MeasureTheory
open Cslib.MachineLearning.Bandit

/-! ### A greedy policy on two arms -/

-- The policy that plays the arm with the greater estimate, arm `0` in case of a tie.
private noncomputable def greedy (c : ℝ) (α : ℕ → ℝ) : ∀ t, History 2 t → Fin 2 :=
  fun t h ↦ if runningEstimate c α t h 1 ≤ runningEstimate c α t h 0 then 0 else 1

-- The policy plays a greatest estimate.
private theorem greedy_spec (c : ℝ) (α : ℕ → ℝ) (t : ℕ) (h : History 2 t) (b : Fin 2) :
    runningEstimate c α t h b ≤ runningEstimate c α t h (greedy c α t h) := by
  unfold greedy
  fin_cases b <;> split_ifs with h' <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

-- In the first round the policy plays arm `0`.
private theorem greedy_zero (c : ℝ) (α : ℕ → ℝ) (h : History 2 0) : greedy c α 0 h = 0 := by
  simp [greedy, runningEstimate]

-- The rewards `1/2` and `1`.
private noncomputable def r₂ : Fin 2 → ℝ := ![1 / 2, 1]

-- Arm `1` is a best arm.
private theorem r₂_best (b : Fin 2) : r₂ b ≤ r₂ 1 := by
  fin_cases b <;> norm_num [r₂]

/-! ### One arm -/

-- With one arm, the policy that plays it has no regret.
example (n : ℕ) : ∑ a, (pullCount a (detRun (fun _ _ ↦ (0 : Fin 1)) (fun _ ↦ fun _ ↦ 1) n) : ℝ) *
    ((1 : ℝ) - 1) = 0 := by
  simp

-- The estimate of the only arm after `n` rounds, with the start `2` and the step `1/2`.
example (n : ℕ) : runningEstimate 2 (fun _ ↦ 1 / 2) n
    (detRun (fun _ _ ↦ (0 : Fin 1)) (fun _ ↦ fun _ ↦ (1 : ℝ)) n) 0 = 1 + (1 / 2) ^ n := by
  rw [(optimisticStart_pullCount_le 2 (fun _ ↦ 1 / 2) (fun _ _ ↦ (0 : Fin 1)) (fun _ ↦ 1)).1]
  have : pullCount 0 (detRun (fun _ _ ↦ (0 : Fin 1)) (fun _ ↦ fun _ ↦ (1 : ℝ)) n) = n := by
    have := sum_pullCount (detRun (fun _ _ ↦ (0 : Fin 1)) (fun _ ↦ fun _ ↦ (1 : ℝ)) n)
    simpa using this
  rw [this, prod_const, card_range]
  norm_num

/-! ### Two arms, constant step `1/2` -/

-- The worse arm is played at most twice.
example (n : ℕ) : pullCount 0 (detRun (greedy 2 fun _ ↦ 1 / 2) (fun _ ↦ r₂) n) ≤ 2 :=
  (optimisticStart_pullCount_le 2 (fun _ ↦ 1 / 2) _ r₂).2.2 (greedy_spec 2 _) 1 r₂_best
    (by norm_num [r₂]) (fun _ ↦ ⟨by norm_num, by norm_num⟩) 0 2 (by norm_num [r₂]) n

-- Over a long horizon, the worse arm is played exactly twice.
example : ∃ n₀, ∀ n, n₀ ≤ n → pullCount 0 (detRun (greedy 2 fun _ ↦ 1 / 2) (fun _ ↦ r₂) n) = 2 := by
  refine optimisticStart_pullCount_eventually 2 (fun _ ↦ 1 / 2) _ r₂ (greedy_spec 2 _) 1 r₂_best
    (by norm_num [r₂]) (fun _ ↦ ⟨by norm_num, by norm_num⟩) ?_ 0 2 (by norm_num [r₂]) ?_
  · simp only [prod_const, card_range]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro j hj
    interval_cases j <;> norm_num [r₂]

-- The ceiling of the constant-step theorem is `2` here.
example : ⌈Real.log ((2 - r₂ 0) / (r₂ 1 - r₂ 0)) / Real.log (1 / (1 - 1 / 2))⌉₊ = 2 := by
  have h3 : Real.log 3 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num)), ← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h3' : 1 < Real.log 3 / Real.log 2 := by
    rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num [r₂]
  exact ⟨h3', h3⟩

/-! ### Equal rewards -/

-- With equal rewards there is no regret.
example (n : ℕ) : ∑ a, (pullCount a (detRun (greedy 2 fun _ ↦ 1 / 2) (fun _ ↦ fun _ ↦ 1) n) : ℝ) *
    ((fun _ : Fin 2 ↦ (1 : ℝ)) 1 - (fun _ : Fin 2 ↦ (1 : ℝ)) a) = 0 := by
  simp

/-! ### Averages -/

-- With averages, the worse arm is played at most `⌈(2 - 1)/(1 - 1/2)⌉ = 2` times.
example (n : ℕ) :
    pullCount 0 (detRun (greedy 2 fun j ↦ 1 / ((j : ℝ) + 2)) (fun _ ↦ r₂) n) ≤ 2 := by
  have h := ((optimisticStart_average 2 _ r₂ (greedy_spec 2 _) 1 r₂_best
    (by norm_num [r₂])).2.1 0 (by norm_num [r₂])).1 n
  have h2 : ⌈(2 - r₂ 1) / (r₂ 1 - r₂ 0)⌉₊ = 2 := by norm_num [r₂]
  rwa [h2] at h

/-! ### Starting too low -/

-- Starting at `0`, the worse arm, played first, is played in every round: regret `n / 2`.
example (n : ℕ) : ∑ a, (pullCount a (detRun (greedy 0 fun _ ↦ 1 / 2) (fun _ ↦ r₂) n) : ℝ) *
    (r₂ 1 - r₂ a) = n / 2 := by
  have h := (pessimisticStart_first_arm 0 (fun _ ↦ 1 / 2) _ r₂ (greedy_spec 0 _)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by norm_num) (by rw [greedy_zero]; norm_num [r₂])).2 1 n
  rw [h, greedy_zero]
  norm_num [r₂]
  ring

/-! ### Noise -/

-- A table of rewards: arm `0` pays `0` first, then `1`; arm `1` pays `1/4`.
private noncomputable def x₀ : ℕ → Fin 2 → ℝ := fun m a ↦ if a = 0 then (if m = 0 then 0 else 1)
  else 1 / 4

-- Arm `0` is played exactly once in five rounds.
example : pullCount 0 (detRun (greedy 2 fun _ ↦ 1) x₀ 5) = 1 := by
  refine ((optimisticStart_stops_early (Ω := Unit) _ (greedy_spec 2 _) (greedy_zero 2 _ _)).1 x₀
    (fun m ↦ ?_) (fun m ↦ by simp [x₀]) 5 (by norm_num)).2 (by simp [x₀])
  by_cases hm : m = 0 <;> simp [x₀, hm]

-- The rewards on two outcomes: a first reward `0` of arm `0` on `false`.
private noncomputable def X : Bool → ℕ → Fin 2 → ℝ := fun ω m a ↦
  if a = 0 then (if ω = false ∧ m = 0 then 0 else 1) else 1 / 4

-- The measure that gives `false` the probability `1/4`.
private noncomputable def P : Measure Bool :=
  (1 / 4 : ENNReal) • Measure.dirac false + (3 / 4 : ENNReal) • Measure.dirac true

-- With probability `1/4`, arm `0` is played exactly once in five rounds.
example : P.real {ω | pullCount 0 (detRun (greedy 2 fun _ ↦ 1) (X ω) 5) = 1} = 1 / 4 := by
  refine (optimisticStart_stops_early _ (greedy_spec 2 _) (greedy_zero 2 _ _)).2 P X
    (fun ω m ↦ ?_) (fun ω m ↦ by simp [X]) ?_ 5 (by norm_num)
  · by_cases h : ω = false ∧ m = 0 <;> simp [X, h]
  · have hs : {ω | X ω 0 0 = 0} = {false} := by
      ext ω
      cases ω <;> simp [X]
    rw [hs, measureReal_def, P]
    simp

end CSLibExtTest.MachineLearning.Bandit.OptimisticStart
