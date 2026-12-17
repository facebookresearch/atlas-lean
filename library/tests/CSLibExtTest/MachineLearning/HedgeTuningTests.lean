/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.HedgeTuning

/-! Import-client tests for `CSLibExt.MachineLearning.HedgeTuning`. -/

namespace CSLibExtTest.HedgeTuning

open Cslib.MachineLearning.Hedge Real

/-- Three experts, two rounds with losses in `[0, 1]`. -/
noncomputable def ls3 : List (Fin 3 → ℝ) := [![0, 1, 1 / 2], ![1, 0, 1 / 2]]

theorem ls3_bounded : Bounded ls3 := by
  intro ℓ hℓ i
  simp only [ls3, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl <;> fin_cases i <;> norm_num

/-- The tuned bound applies with `T = 2`, `n = 3`. -/
example (i : Fin 3) :
    algLoss (√(8 * log 3 / 2)) ls3 (fun _ => 1) - expertLoss i ls3 ≤ √(2 * log 3 / 2) := by
  have := regret_le_sqrt_half ls3 ls3_bounded (by simp [ls3]) (by norm_num) i
  simpa [ls3] using this

/-- The tuned bound is the minimum of the Hoeffding bound: equality at the tuned rate,
for `T = 2` and `L = log 3`. -/
example : log 3 / √(8 * log 3 / 2) + √(8 * log 3 / 2) * 2 / 8 = √(2 * log 3 / 2) := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  have h1 : √(8 * log 3 / 2) = 2 * √(log 3) := by
    rw [show 8 * log 3 / 2 = 2 ^ 2 * log 3 by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have h2 : √(2 * log 3 / 2) = √(log 3) := by congr 1; ring
  have hs : 0 < √(log 3) := sqrt_pos.2 hl
  rw [h1, h2]
  field_simp
  rw [sq_sqrt hl.le]
  ring

/-- Costs in `[-1, 1]`: the regret scales by the width `2`. -/
example (i : Fin 3) :
    algCost 1 (-1) 1 [![-1, 1, 0]] (fun _ => 1) - expertLoss i [![-1, 1, 0]] ≤
      (1 - -1) * (log 3 / 1 + 1 * 1 / 8) := by
  have := costRegret_le (η := 1) one_pos (by norm_num : (-1 : ℝ) < 1) [![-1, 1, 0]]
    (by intro c hc j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        fin_cases j <;> norm_num) i
  simpa using this

/-- Degenerate interval: constant costs `5`, regret exactly `0`. -/
example (η : ℝ) (i : Fin 3) :
    algCost η 5 5 [fun _ : Fin 3 => (5 : ℝ), fun _ => 5] (fun _ => 1) =
      expertLoss i [fun _ : Fin 3 => (5 : ℝ), fun _ => 5] :=
  algCost_eq_expertLoss_of_forall_eq _ _ (fun _ => one_pos)
    (by intro c hc j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> rfl) i

/-- With `η = 0` Hedge never moves: two rounds of `(0, 1)` cost `1 / 2 + 1 / 2`. -/
example : algLoss 0 [TwoRounds.loss, TwoRounds.loss] (fun _ => 1) -
    expertLoss 0 [TwoRounds.loss, TwoRounds.loss] = 1 := by
  rw [TwoRounds.regret_eq]; norm_num

/-- Two rounds of costs `(0, 2)` on `[0, 2]`: the weights update on the normalized losses
`(0, 1)`, so the second round pays `2 e^{-η} / (1 + e^{-η})`. Updating on the raw costs would give
`2 e^{-2η} / (1 + e^{-2η})` instead. -/
example (η : ℝ) :
    algCost η 0 2 [![0, 2], ![0, 2]] (fun _ => 1) = 1 + 2 / (1 + exp η) := by
  have hn : normalizeLoss 0 2 (![0, 2] : Fin 2 → ℝ) = TwoRounds.loss := by
    funext i; fin_cases i <;> norm_num [normalizeLoss, TwoRounds.loss]
  have h := TwoRounds.regret_eq η
  have he : expertLoss 0 [TwoRounds.loss, TwoRounds.loss] = 0 := by
    simp [expertLoss, TwoRounds.loss]
  rw [he, sub_zero] at h
  rw [algCost_eq_algLoss_normalize (by norm_num : (0 : ℝ) < 2) (by norm_num) _ _
    (fun _ => one_pos)]
  simp only [List.map_cons, List.map_nil, hn, h, List.length_cons, List.length_nil]
  push_cast
  ring

/-- Gains `(1, 0)` on `[0, 1]`: the algorithm collects `3 / 2 - 1 / (1 + e^η)`, so its gain
regret against expert `0` (total gain `2`) is `1 / 2 + 1 / (1 + e^η) > 0`. -/
example (η : ℝ) :
    algGain η 0 1 [![1, 0], ![1, 0]] (fun _ : Fin 2 => 1) = 3 / 2 - 1 / (1 + exp η) := by
  unfold algGain
  rw [neg_zero]
  have hn : normalizeLoss (-1) 0 (fun j => -((![1, 0] : Fin 2 → ℝ) j)) = TwoRounds.loss := by
    funext i; fin_cases i <;> norm_num [normalizeLoss, TwoRounds.loss]
  have h := TwoRounds.regret_eq η
  have he : expertLoss 0 [TwoRounds.loss, TwoRounds.loss] = 0 := by
    simp [expertLoss, TwoRounds.loss]
  rw [he, sub_zero] at h
  rw [algCost_eq_algLoss_normalize (by norm_num : (-1 : ℝ) < 0) (by norm_num) _ _
    (fun _ => one_pos)]
  simp only [List.map_cons, List.map_nil, hn, h, List.length_cons, List.length_nil]
  push_cast
  ring

/-- The draw probabilities for the two-round example add up to `1` over the four sequences. -/
example (η : ℝ) :
    ∑ d : Fin 2 → Fin 2, drawProb η [TwoRounds.loss, TwoRounds.loss] (fun _ => 1) (List.ofFn d) =
      1 :=
  sum_drawProb (n := 2) (η := η) (by norm_num) [TwoRounds.loss, TwoRounds.loss] _
    (fun _ => one_pos)

end CSLibExtTest.HedgeTuning
