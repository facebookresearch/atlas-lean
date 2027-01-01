/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PACLearning.ActiveLearningThreshold
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for active learning of a threshold

* Exact sums over all orders: three points with the threshold $1$ give $15 = 3!(H_1 + H_2)$ labels,
  four points with the threshold $2$ give $72 = 4!(H_2 + H_2)$, three points with the threshold $0$
  give $11 = 3!\,H_3$.
* A thousand points: for every threshold $k \le 1000$ the learner asks on average for fewer than
  $16$ labels,
  from $2(1 + \ln 1000) < 16$.
* Binary search on three points outputs the labels of every threshold with two labels each, and
  every correct adaptive learner on three points asks for at least $\lceil \log_2 4 \rceil = 2$
  labels for some threshold.
* Three points, at most one positive point: every adaptive learner that outputs each target asks for
    at least $3$ labels when no point is positive.

Assumed hypotheses: $k \le 1000$ in the example with a thousand points, and the correctness of the
learner on the targets in the examples for an arbitrary adaptive learner. All other hypotheses are
proved.
-/

namespace CSLibExtTest.ActiveLearningThreshold

open Finset Cslib.MachineLearning.PACLearning.ActiveLearningThreshold

/-- Three points with the threshold `1`: summed over the `6` orders the learner asks for `15`
labels, that is `3! (H_1 + H_2)`. -/
example : ∑ σ : Equiv.Perm (Fin 3), calQueries 1 σ = 15 := by decide

/-- A thousand points: for every threshold `k ≤ 1000` the learner asks on average for fewer than
`16` labels.
-/
example (k : ℕ) (hk : k ≤ 1000) :
    ∑ σ : Equiv.Perm (Fin 1000), (calQueries k σ : ℝ) < (1000).factorial * 16 := by
  have h := (sum_calQueries (n := 1000) hk).2 (by norm_num)
  have hlog : Real.log 1000 < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h7]
    calc (1000 : ℝ) < 2.7182818283 ^ 7 := by norm_num
      _ < Real.exp 1 ^ 7 := by gcongr
  have hf : (0 : ℝ) < (1000).factorial := by exact_mod_cast Nat.factorial_pos _
  push_cast at h
  nlinarith

/-- Four points with the threshold `2`: summed over the `24` orders the learner asks for `72`
labels, that is `4! (H_2 + H_2)`. -/
example : ∑ σ : Equiv.Perm (Fin 4), calQueries 2 σ = 72 := by decide

/-- Three points with the threshold `0`, all labelled `1`: summed over the `6` orders the learner
asks for `11` labels, that is `3! H_3`. -/
example : ∑ σ : Equiv.Perm (Fin 3), calQueries 0 σ = 11 := by decide

/-- Binary search on three points: ask for point `1`, then for point `0` or point `2`. It outputs
the labels of every threshold `k ≤ 3` and asks for two labels for each. -/
example :
    let T : LabelTree 3 := .ask 1
      (.ask 2 (.done (thresholdLabel 3)) (.done (thresholdLabel 2)))
      (.ask 0 (.done (thresholdLabel 1)) (.done (thresholdLabel 0)))
    ∀ k ≤ 3, T.eval (thresholdLabel k) = thresholdLabel k ∧ T.cost (thresholdLabel k) = 2 := by
  decide

/-- Three points: every adaptive learner that outputs the labels of every threshold `k ≤ 3` asks
for at least `⌈log₂ 4⌉ = 2` labels for some threshold. -/
example (T : LabelTree 3) (hT : ∀ k ≤ 3, T.eval (thresholdLabel k) = thresholdLabel k) :
    ∃ k ≤ 3, 2 ≤ T.cost (thresholdLabel k) := by
  have h := exists_cost_ge_clog T hT
  have h4 : Nat.clog 2 (3 + 1) = 2 := by decide
  rwa [h4] at h

/-- Three points, targets with at most one positive point: every adaptive learner that outputs
each of them asks for at least `3` labels when no point is positive. -/
example (T : LabelTree 3) (h0 : T.eval (fun _ ↦ false) = fun _ ↦ false)
    (h1 : ∀ j, T.eval (fun i ↦ decide (i = j)) = fun i ↦ decide (i = j)) :
    3 ≤ T.cost fun _ ↦ false :=
  le_cost_of_singletons T h0 h1

end CSLibExtTest.ActiveLearningThreshold
