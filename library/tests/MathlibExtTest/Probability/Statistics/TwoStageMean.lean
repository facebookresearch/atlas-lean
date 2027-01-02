/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.TwoStageMean
import Mathlib.Tactic

/-!
# Tests for the two-stage mean

Two equally likely questions, answered right with probabilities `1/4` and `3/4`; an answer is
right (`true`, value `1`) or wrong (`false`, value `0`). Then `J = 1/2`, `B = 1/16` and
`W = 3/16`. Every hypothesis of the theorems is proved.

* With `n = 2` questions and `m = 3` answers each, `E M = 1/2` and `Var M = 1/16`, and
  `B + W = 1/4 = J(1 - J)`.
* With a cost `a = 3` per question, `b = 1` per answer and a budget `K = 6`, the best number of
  answers is `m* = 3`, with `n* = 1` question and variance `1/8`, the bound; with `m = 1` and
  `n = 3/2`, which also spends the budget, the variance is `1/6`, above it.
* When only the answers cost something, the variance with `m ≥ 1` answers per question is at least
  `(B + W) b / K = 1/(4K)`, with equality for `m = 1` and `n = K`.
* Edge cases of the bound: it is attained with `a = B = 0` and with `b = W = 0`; with no cost at
  all and `K = 0` it is read as `0`; with `b = 0` the bound for `m ≥ 1` is `0`.
-/

open Finset MathlibExt.Probability.Statistics.TwoStageMean
open MathlibExt.Probability.FiniteProbability (expectation variance)

namespace MathlibExtTest.TwoStageMean

-- The two questions are equally likely.
private noncomputable def ν : Fin 2 → ℝ := fun _ ↦ 1 / 2

-- The probability that question `x` is answered right.
private noncomputable def q : Fin 2 → ℝ := ![1 / 4, 3 / 4]

-- The law of an answer: right with probability `q x`.
private noncomputable def κ : Fin 2 → Bool → ℝ := fun x y ↦ if y then q x else 1 - q x

-- The value of an answer: `1` if right, `0` if wrong.
private noncomputable def v : Bool → ℝ := fun y ↦ if y then 1 else 0

private theorem hν : ∑ x, ν x = 1 := by simp [ν]

private theorem hκ : ∀ x, ∑ y, κ x y = 1 := fun x ↦ by simp [κ]

-- The mean and the variance of an answer to each question.
private theorem expectation_κ (x : Fin 2) : expectation (κ x) v = q x := by
  simp [expectation, κ, v]

private theorem variance_κ (x : Fin 2) : variance (κ x) v = q x * (1 - q x) := by
  simp only [MathlibExt.Probability.FiniteProbability.variance, expectation_κ]
  simp [expectation, κ, v]
  ring

-- `J = 1/2`, `B = 1/16`, `W = 3/16`.
private theorem J_eq : expectation ν q = 1 / 2 := by
  simp [expectation, ν, q, Fin.sum_univ_two]; norm_num

private theorem B_eq : variance ν q = 1 / 16 := by
  simp only [MathlibExt.Probability.FiniteProbability.variance, J_eq]
  simp [expectation, ν, q, Fin.sum_univ_two]; norm_num

private theorem W_eq : expectation ν (fun x ↦ q x * (1 - q x)) = 3 / 16 := by
  simp [expectation, ν, q, Fin.sum_univ_two]; norm_num

-- With two questions and three answers each: `E M = 1/2`, `Var M = 1/16`, and `B + W = J(1 - J)`.
example : expectation (fun ω : Fin 2 → Fin 2 × (Fin 3 → Bool) ↦
      ∏ i, (ν (ω i).1 * ∏ j, κ (ω i).1 ((ω i).2 j)))
      (fun ω ↦ (∑ i, ∑ j, v ((ω i).2 j)) / ((2 : ℕ) * (3 : ℕ))) = 1 / 2 ∧
    variance (fun ω : Fin 2 → Fin 2 × (Fin 3 → Bool) ↦
      ∏ i, (ν (ω i).1 * ∏ j, κ (ω i).1 ((ω i).2 j)))
      (fun ω ↦ (∑ i, ∑ j, v ((ω i).2 j)) / ((2 : ℕ) * (3 : ℕ))) = 1 / 16 ∧
    variance ν q + expectation ν (fun x ↦ q x * (1 - q x)) =
      expectation ν q * (1 - expectation ν q) := by
  obtain ⟨hE, hV, h01⟩ := expectation_variance_twoStageMean hν hκ v (n := 2) (m := 3)
    (by norm_num) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl) (p := q)
    (s := fun x ↦ q x * (1 - q x)) (fun x ↦ (expectation_κ x).symm)
    (fun x ↦ (variance_κ x).symm)
  refine ⟨hE.trans J_eq, ?_, (h01 fun y ↦ by cases y <;> simp [v]).2⟩
  rw [hV, B_eq, W_eq]
  norm_num

-- With `a = 3`, `b = 1` and `K = 6`, the best allocation is `m* = 3` answers for `n* = 1`
-- question, with variance `1/8`, the bound.
example : √(3 * (3 / 16) / (1 * (1 / 16))) = (3 : ℝ) ∧
    ((1 / 16 + 3 / 16 / 3) / 1 : ℝ) = (√(3 * (1 / 16)) + √(1 * (3 / 16))) ^ 2 / 6 ∧
    ((√(3 * (1 / 16)) + √(1 * (3 / 16))) ^ 2 / 6 : ℝ) = 1 / 8 := by
  have hm : √(3 * (3 / 16) / (1 * (1 / 16))) = (3 : ℝ) := by
    rw [show (3 : ℝ) * (3 / 16) / (1 * (1 / 16)) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := ((le_variance_of_cost_le (a := 3) (b := 1) (B := 1 / 16) (W := 3 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 6 (by norm_num)).2.2.2
  rw [hm] at h
  have hb : (√(3 * (1 / 16)) + √(1 * (3 / 16)) : ℝ) ^ 2 = 3 / 4 := by
    rw [show (1 : ℝ) * (3 / 16) = 3 * (1 / 16) by norm_num, ← two_mul, mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hm, ?_, by rw [hb]; norm_num⟩
  rw [← h]
  norm_num

-- With the same costs, `m = 1` answer for each of `n = 3/2` questions spends the budget but has
-- variance `1/6`, above the bound `1/8`: equality needs `b B m² = a W`.
example : ((1 / 16 + 3 / 16 / 1) / (3 / 2) : ℝ) ≠ (√(3 * (1 / 16)) + √(1 * (3 / 16))) ^ 2 / 6 := by
  intro h
  have := ((le_variance_of_cost_le (a := 3) (b := 1) (B := 1 / 16) (W := 3 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 (by norm_num) (3 / 2) 1 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h
  norm_num at this

-- When only the answers cost something, one answer per question is best among the numbers
-- `m ≥ 1`: for `b = 1`, every allocation with `m ≥ 1` and `n m ≤ K` has variance at least
-- `(B + W)/K = J (1 - J)/K = 1/(4K)`, with equality for `m = 1` and `n = K`.
example (n m K : ℝ) (hn : 0 < n) (hm : 1 ≤ m) (hK : n * m * 1 ≤ K) :
    1 / (4 * K) ≤ (1 / 16 + 3 / 16 / m) / n := by
  have h := ((le_variance_of_cost_le (a := 0) (b := 1) (B := 1 / 16) (W := 3 / 16)
    le_rfl (by norm_num) (by norm_num) (by norm_num)).2.2.2 n m K hn hm hK).1
  convert h using 1
  ring

example (K : ℝ) (hK : 0 < K) : (1 / 16 + 3 / 16 / 1) / K = ((1 / 16 + 3 / 16) * 1 / K : ℝ) := by
  have h := ((le_variance_of_cost_le (a := 0) (b := 1) (B := 1 / 16) (W := 3 / 16)
    le_rfl (by norm_num) (by norm_num) (by norm_num)).2.2.2 K 1 K hK le_rfl
    (by norm_num)).2 (by norm_num) (by norm_num)
  exact h.2 ⟨rfl, by ring⟩

-- The bound is also attained in degenerate cases: with `a = B = 0` and with `b = W = 0`.
example : ((0 + 1 / 1) / 1 : ℝ) = (√(0 * 0) + √(1 * 1)) ^ 2 / 1 :=
  ((le_variance_of_cost_le (a := 0) (b := 1) (B := 0) (W := 1) le_rfl zero_le_one le_rfl
    zero_le_one).2.1 (by norm_num) 1 1 1 one_pos one_pos one_pos (by norm_num)).2
    ⟨by norm_num, by norm_num⟩

example : ((1 + 0 / 1) / 1 : ℝ) = (√(1 * 1) + √(0 * 0)) ^ 2 / 1 :=
  ((le_variance_of_cost_le (a := 1) (b := 0) (B := 1) (W := 0) zero_le_one le_rfl zero_le_one
    le_rfl).2.1 (by norm_num) 1 1 1 one_pos one_pos one_pos (by norm_num)).2
    ⟨by norm_num, by norm_num⟩

-- With no cost and `K = 0` the bound is read as `0`.
example (n m : ℝ) (hn : 0 < n) (hm : 0 < m) :
    (√(0 * 1) + √(0 * 1)) ^ 2 / 0 ≤ ((1 + 1 / m) / n : ℝ) :=
  (le_variance_of_cost_le (a := 0) (b := 0) (B := 1) (W := 1) le_rfl le_rfl zero_le_one
    zero_le_one).1 n m 0 hn hm (by simp)

-- With `b = 0` the bound for `m ≥ 1` is `0`.
example (n m K : ℝ) (hn : 0 < n) (hm : 1 ≤ m) (hK : 0 ≤ K) :
    (1 + 1) * 0 / K ≤ ((1 + 1 / m) / n : ℝ) :=
  ((le_variance_of_cost_le (a := 0) (b := 0) (B := 1) (W := 1) le_rfl le_rfl zero_le_one
    zero_le_one).2.2.2 n m K hn hm (by simpa using hK)).1

end MathlibExtTest.TwoStageMean
