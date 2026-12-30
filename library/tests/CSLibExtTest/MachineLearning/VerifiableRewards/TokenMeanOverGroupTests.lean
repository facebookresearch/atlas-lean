/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.TokenMeanOverGroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the policy-gradient loss averaged over the tokens of a group

* Two answers of lengths $1$ and $100$, each of probability $1/2$, and groups of $G = 2$ answers:
  the token weights are $103/202$ and $301/20200$, so that the short answer weighs
  $10300/301 \approx 34.2$ times as much as the long one, against $100$ times for $G = 1$.
* The same answers and every $G \ge 2$: the ratio of the token weights is below $100$, and it
  tends to $1$ as $G$ grows.

The hypotheses of the theorems are proved for these examples: the probabilities $1/2$ are
nonnegative with sum $1$, the lengths are at least $m = 1 > 0$, and $0 < l_1 = 1 < l_2 = 100$.
-/

open Filter Topology Cslib.MachineLearning.VerifiableRewards

-- Each of the two answers has probability `1/2`.
private noncomputable def half : Bool → ℝ := fun _ => 1 / 2

-- The answer `true` has length `100`, the answer `false` length `1`.
private noncomputable def twoLengths : Bool → ℝ := fun a => if a then 100 else 1

-- The token weight for groups of two answers, as a sum over the other answer.
private lemma weight_two (l : ℝ) :
    groupTokenWeight 1 half twoLengths l =
      2 * (1 / 2 * (1 / (l + 100)) + 1 / 2 * (1 / (l + 1))) := by
  unfold groupTokenWeight MathlibExt.Probability.FiniteProbability.expectation
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  simp only [half, twoLengths, Equiv.funUnique_symm_apply, Fin.prod_univ_one, Fin.sum_univ_one]
  norm_num

example : groupTokenWeight 1 half twoLengths 1 = 103 / 202 ∧
    groupTokenWeight 1 half twoLengths 100 = 301 / 20200 ∧
    groupTokenWeight 1 half twoLengths 1 / groupTokenWeight 1 half twoLengths 100 = 10300 / 301 ∧
    groupTokenWeight 0 half twoLengths 1 / groupTokenWeight 0 half twoLengths 100 = 100 := by
  have h0 := (groupTokenWeight_spec (π := half) (ℓ := twoLengths) (fun _ => by norm_num [half])
    (by norm_num [half]) (m := 1) one_pos (fun a => by cases a <;> norm_num [twoLengths])
    (l₁ := 1) (l₂ := 100) one_pos (by norm_num)).1
  refine ⟨by rw [weight_two]; norm_num, by rw [weight_two]; norm_num,
    by rw [weight_two, weight_two]; norm_num, by rw [h0, h0]; norm_num⟩

example : (∀ n, 1 ≤ n →
      groupTokenWeight n half twoLengths 1 / groupTokenWeight n half twoLengths 100 < 100) ∧
    Tendsto (fun n => groupTokenWeight n half twoLengths 1 / groupTokenWeight n half twoLengths 100)
      atTop (𝓝 1) := by
  obtain ⟨-, -, -, h4, h5⟩ := groupTokenWeight_spec (π := half) (ℓ := twoLengths)
    (fun _ => by norm_num [half]) (by norm_num [half]) (m := 1) one_pos
    (fun a => by cases a <;> norm_num [twoLengths]) (l₁ := 1) (l₂ := 100) one_pos (by norm_num)
  exact ⟨fun n hn => by simpa using h4 n hn, h5⟩
