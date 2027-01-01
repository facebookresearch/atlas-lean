/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.TestSetLeak
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for a test-set leak

* Models right with probabilities $0.7$ and $0.6$ on $1000$ questions: the threshold share is $1/4$,
  and a leak of $300$ questions to the weaker model ranks it first on average.
* The same models with $900$ questions leaked to both: the mean gap is $10$ right answers, against
  $100$ without a leak.
* With mutually independent answers and $500$ questions leaked to the weaker of the same two models,
  it fails to rank strictly first with probability less than $10^{-5}$.

Assumed hypotheses: the size of the leaked set in each example. All other hypotheses are proved.
-/

namespace CSLibExtTest.TestSetLeak

open Finset Cslib.MachineLearning.TestSetLeak
open Cslib.MachineLearning.LatentVariable.BernoulliMixture (bernPMF)

/-- A model right with probability `0.7` against a model right with probability `0.6`: on `1000`
questions, a leak of `300` questions to the second model ranks it first on average, and the
threshold share is `(0.7 - 0.6)/(1 - 0.6) = 1/4`. -/
example (L : Finset (Fin 1000)) (hL : #L = 300) :
    ((1000 : ℕ) : ℝ) * 0.7 < #L + ((1000 : ℕ) - #L) * 0.6 ∧
      ((0.7 : ℝ) - 0.6) / (1 - 0.6) = 1 / 4 := by
  refine ⟨?_, by norm_num⟩
  rw [leak_threshold (N := 1000) (by norm_num) (by norm_num) L, hL]
  norm_num

/-- The same models with a leak of `900` questions to both: the mean gap of right answers is
`100 · 0.1 = 10`, against `1000 · 0.1 = 100` without the leak. -/
example (L : Finset (Fin 1000)) (hL : #L = 900) :
    ∑ x, bernPMF (fun _ ↦ 0.7) x * leakScore L x -
        ∑ y, bernPMF (fun _ ↦ 0.6) y * leakScore L y = 10 ∧
    ∑ x : Fin 1000 → Bool, bernPMF (fun _ ↦ 0.7) x * leakScore ∅ x -
        ∑ y : Fin 1000 → Bool, bernPMF (fun _ ↦ 0.6) y * leakScore ∅ y = 100 := by
  refine ⟨?_, ?_⟩
  · rw [shared_leak, sum_const, card_sdiff_of_subset (subset_univ L), hL]
    norm_num
  · rw [shared_leak, sum_const, sdiff_empty]
    norm_num

/-- The same models with mutually independent answers on `1000` questions, `500` of them leaked to
the second model: the second model fails to rank strictly above the first with probability less than
`10⁻⁵`. -/
example (L : Finset (Fin 1000)) (hL : #L = 500) :
    ∑ x : Fin 1000 → Bool, ∑ y, bernPMF (fun _ ↦ 0.7) x * bernPMF (fun _ ↦ 0.6) y *
      (if leakScore L y ≤ leakScore ∅ x then 1 else 0) < 1e-5 := by
  have hm : (0.1 : ℝ) = (#L + ∑ i ∈ univ \ L, (0.6 : ℝ) - ∑ i : Fin 1000, (0.7 : ℝ)) / 1000 := by
    rw [sum_const, sum_const, card_sdiff_of_subset (subset_univ L), hL]
    norm_num
  have h := (prob_reversed (fun _ ↦ 0.7) (fun _ ↦ 0.6) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) L (by norm_num) (m := 0.1) (by exact_mod_cast hm)).1 (by norm_num)
  refine h.trans_lt ?_
  rw [hL]
  have h13 : (100000 : ℝ) < Real.exp 13 := by
    have he := Real.exp_one_gt_d9
    have : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (100000 : ℝ) < 2.7182818283 ^ 13 := by norm_num
      _ < Real.exp 1 ^ 13 := by gcongr
  have hle : Real.exp (-2 * (1000 : ℕ) ^ 2 * (0.1 : ℝ) ^ 2 / (2 * (1000 : ℕ) - (500 : ℕ))) ≤
      Real.exp (-13) := Real.exp_le_exp.mpr (by norm_num)
  refine hle.trans_lt ?_
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  calc (1e-5 : ℝ)⁻¹ = 100000 := by norm_num
    _ < Real.exp 13 := h13

end CSLibExtTest.TestSetLeak
