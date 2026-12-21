/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity.LocalTesting

open Finset
open scoped BigOperators

/-- **Testing whether a word is constant.** In a nonempty finite binary word, let $d$ be the smaller
of the fractions of zeros and ones. Sampling two positions independently with replacement
and rejecting when their bits differ has rejection probability $2d(1-d)$, which is at least
$d$. Thus the two-query test has perfect completeness and rejection rate one with respect to
distance from the nearer constant word.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Example 7.12, p. 179, states the two-query test and its rejection
probability in squared-bias form. Exercise 7.4, p. 195, asks for verification. The equivalent
expression $2d(1-d)$ and guarantee are proved here. -/
theorem repetition_pair_test {I : Type*} [Fintype I] [Nonempty I] (w : I → Bool) :
    let dist := min (𝔼 i, if w i then (1 : ℝ) else 0) (𝔼 i, if w i then (0 : ℝ) else 1)
    let reject := 𝔼 i, 𝔼 j, if w i ≠ w j then (1 : ℝ) else 0
    reject = 2 * dist * (1 - dist) ∧ dist ≤ reject := by
  intro dist reject
  let p (i) : ℝ := if w i then 1 else 0
  let q (i) : ℝ := if w i then 0 else 1
  have tot : (𝔼 i, p i) + (𝔼 i, q i) = 1 := by
    rw [← expect_add_distrib]; simpa using expect_congr (s := univ) rfl (fun i _ =>
      show p i + q i = 1 by cases e : w i <;> simp [e,p,q])
  have nonP : 0 ≤ 𝔼 i, p i := expect_nonneg fun i _ => by dsimp [p]; split <;> norm_num
  have nonQ : 0 ≤ 𝔼 i, q i := expect_nonneg fun i _ => by dsimp [q]; split <;> norm_num
  have fact (i j) : (if w i ≠ w j then (1 : ℝ) else 0) = p i * q j + q i * p j := by
    cases e : w i <;> cases e' : w j <;> simp [p,q,e,e']
  have e : reject = 2 * (𝔼 i, p i) * 𝔼 j, q j := by
    simp only [reject,fact,expect_add_distrib, ← mul_expect, ← expect_mul]; ring
  change reject = 2 * min (𝔼 i, p i) (𝔼 i, q i) * (1 - min (𝔼 i, p i) (𝔼 i, q i)) ∧
    min (𝔼 i, p i) (𝔼 i, q i) ≤ reject
  rw [e]; rcases le_total (𝔼 i, p i) (𝔼 j, q j) with h|h
  · rw [min_eq_left h]; constructor <;>
      nlinarith [mul_nonneg nonP (sub_nonneg.mpr h),congrArg ((𝔼 i, p i) * ·) tot]
  · rw [min_eq_right h]; constructor <;>
      nlinarith [mul_nonneg nonQ (sub_nonneg.mpr h),congrArg ((𝔼 i, q i) * ·) tot]

end MathlibExt.Complexity.LocalTesting
