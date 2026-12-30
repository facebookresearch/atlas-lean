/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Planning.DepthFirstWithChecker
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for depth-first search with an exact checker

The examples evaluate the search on a tree with two candidates. For labels that are mutually
independent across candidates and levels, each right with probability 1/2, they give the success
probability and the mean number of checks for two candidates per step at depth 2 and for three
candidates per step at depth 20, the mean count of full expansion there and the limit of the mean
number of checks per step; for one candidate per step they take every real $p$ and every depth, the
labels being independent and each right with probability $p$ when $0 \le p \le 1$. Every hypothesis
is proved. -/

open Finset Filter Topology
open MathlibExt.Probability.FiniteProbability (expectation)
open StatMech.Percolation (survivalProb)

namespace Cslib.Planning.DepthFirstWithChecker

/-- At depth 0 the search returns the empty chain and checks nothing. -/
example (t : LabelledTree 3 0) : search 0 t = some [] ∧ checks 0 t = 0 := ⟨rfl, rfl⟩

-- Two candidates at one step, the first wrong and the second right.
private def wrongRight : LabelledTree 2 1 := fun j => (decide (j = 1), ())

/-- With the first of two candidates wrong and the second right, the search returns the second
and checks both. -/
example : search 1 wrongRight = some [1] ∧ checks 1 wrongRight = 2 := by decide

-- The success probabilities for two candidates per step, with independent labels, each right with
-- probability 1/2.
private theorem two_half_success :
    successProb 2 (1 / 2) 1 = 3 / 4 ∧ successProb 2 (1 / 2) 2 = 39 / 64 := by
  obtain ⟨h0, hs, -⟩ := successProb_succ_and_tendsto (m := 2) (1 / 2)
  have h1 : successProb 2 (1 / 2) 1 = 3 / 4 := by rw [hs, h0]; norm_num
  exact ⟨h1, by rw [hs, h1]; norm_num⟩

/-- With two candidates per step and all labels mutually independent across candidates and levels,
each right with probability 1/2, a right chain of 2 steps exists with probability 39/64, and
depth-first search checks 91/32 candidates on average. -/
example : successProb 2 (1 / 2) 2 = 39 / 64 ∧ meanChecks 2 (1 / 2) 2 = 91 / 32 := by
  obtain ⟨h1, h2⟩ := two_half_success
  obtain ⟨c0, cs, -⟩ := meanChecks_succ_and_eq (m := 2) (1 / 2)
  have hq0 := (successProb_succ_and_tendsto (m := 2) (1 / 2)).1
  have c1 : meanChecks 2 (1 / 2) 1 = 3 / 2 := by
    rw [cs, c0, hq0]
    simp [sum_range_succ]
    norm_num
  refine ⟨h2, ?_⟩
  rw [cs, c1, h1]
  simp [sum_range_succ]
  norm_num

/-- With one candidate per step, the weighted sums $q_H$ and $C_H$ are $p^H$ and
$\sum_{h<H} p^h$ for every real $p$. For $0 \le p \le 1$ and labels mutually independent across the
levels, each right with probability $p$, they are the probability that a right chain of $H$ steps
exists and the mean number of checks. -/
example (p : ℝ) (H : ℕ) :
    successProb 1 p H = p ^ H ∧ meanChecks 1 p H = ∑ h ∈ range H, p ^ h := by
  obtain ⟨h0, hs, -⟩ := successProb_succ_and_tendsto (m := 1) p
  obtain ⟨c0, cs, -⟩ := meanChecks_succ_and_eq (m := 1) p
  have hq : ∀ H, successProb 1 p H = p ^ H := by
    intro H
    induction H with
    | zero => rw [h0, pow_zero]
    | succ H ih => rw [hs, ih, pow_succ]; ring
  refine ⟨hq H, ?_⟩
  induction H with
  | zero => simp [c0]
  | succ H ih =>
    rw [cs, ih, sum_range_succ' (fun h => p ^ h)]
    simp only [range_one, sum_singleton, pow_zero, mul_one, pow_succ', ← mul_sum]
    ring

-- With three candidates per step and independent labels, each right with probability 1/2, the
-- success probability stays above 3/4.
private theorem three_half_success (H : ℕ) : 3 / 4 < successProb 3 (1 / 2) H := by
  obtain ⟨h0, hs, hrest⟩ := successProb_succ_and_tendsto (m := 3) (1 / 2)
  induction H with
  | zero => rw [h0]; norm_num
  | succ H ih =>
    rw [hs]
    have hle : successProb 3 (1 / 2) H ≤ 1 := by
      have hanti := (hrest (by norm_num) (by norm_num)).1
      exact (hanti (Nat.zero_le H)).trans h0.le
    have ha : 0 ≤ 1 - 1 / 2 * successProb 3 (1 / 2) H := by linarith
    have hb : 1 - 1 / 2 * successProb 3 (1 / 2) H < 5 / 8 := by linarith
    have := pow_lt_pow_left₀ hb ha (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this ⊢
    linarith

/-- With three candidates per step and all labels mutually independent across candidates and levels,
each right with probability 1/2, a right chain of 20 steps exists with probability above 3/4, and
depth-first search checks at most 40 candidates on average; with one candidate per step and
independent labels, each right with probability 1/2, the chain of 20 steps is right with
probability $(1/2)^{20}$. -/
example : 3 / 4 < successProb 3 (1 / 2) 20 ∧ meanChecks 3 (1 / 2) 20 ≤ 40 ∧
    successProb 1 (1 / 2) 20 = (1 / 2) ^ 20 := by
  refine ⟨three_half_success 20, ?_, ?_⟩
  · have h := (meanChecks_le (m := 3) (1 / 2) 20).1 (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · obtain ⟨h0, hs, -⟩ := successProb_succ_and_tendsto (m := 1) (1 / 2)
    have hq : ∀ H, successProb 1 (1 / 2) H = (1 / 2) ^ H := by
      intro H
      induction H with
      | zero => rw [h0, pow_zero]
      | succ H ih => rw [hs, ih, pow_succ]; ring
    exact hq 20

/-- With three candidates per step and all labels mutually independent across candidates and levels,
each right with probability 1/2, full expansion of 20 steps checks $10457207475 / 524288$ candidates
on average, more than $19945$. -/
example : expectation (treeLaw (1 / 2) 20)
      (fun t : LabelledTree 3 20 => (expandAll 20 t : ℝ)) = 10457207475 / 524288 ∧
    (19945 : ℝ) < 10457207475 / 524288 := by
  refine ⟨?_, by norm_num⟩
  rw [(meanChecks_le (m := 3) (1 / 2) 20).2.2.1]
  simp [sum_range_succ]
  norm_num

/-- With three candidates per step and all labels mutually independent across candidates and levels,
each right with probability 1/2, a right chain survives with positive probability in the limit, and
the mean number of checks per step tends to 2. -/
example : 0 < survivalProb 3 (1 / 2) ∧
    Tendsto (fun H : ℕ => meanChecks 3 (1 / 2) H / H) atTop (𝓝 2) := by
  refine ⟨((successProb_succ_and_tendsto (m := 3) (1 / 2)).2.2 (by norm_num)
    (by norm_num)).2.2.2 (Or.inl (by norm_num)), ?_⟩
  have h := tendsto_meanChecks_div (m := 3) (p := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

end Cslib.Planning.DepthFirstWithChecker
