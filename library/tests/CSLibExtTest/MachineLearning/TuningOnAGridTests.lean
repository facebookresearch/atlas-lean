/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.TuningOnAGrid

/-!
# Tuning a step on a grid: examples

Exact cases of the guarantee `A / η ^ p + B * η ^ s` and of its tuning:

* `A = B = 1` with `p = s = 1`: the best step `1` with the guarantee `2`, and the step `2` with
  `5/2`, that is `5/4` of the best;
* `p = 2` and `s = 1`: the factor `17/12` for a step twice the best one;
* the grid of ratio `4` on `[1, 16]`: `m = 2`, so the points `1`, `4`, `16`, and the factor
  `5/4`; the factor `3/(2√2)` for the ratio `2`;
* `A = 4` and `B = 1`: the best step `2` is the geometric mean of the grid points `1` and `4`,
  which both give `5/4` of the best guarantee;
* the interval `[1, 16]`: the geometric mean `4` and the worst-case factor `17/8`;
* a single point `a = b`: the factor `1`;
* Hedge with a learning rate twice the tuned one: at most `5/4` of the tuned guarantee.
-/

namespace CSLibExtTest.MachineLearning.TuningOnAGrid

open Real Cslib.MachineLearning.TuningOnAGrid

/-- **For $A = B = 1$ and equal powers $1$, the best step is $1$ with the guarantee $2$, and the
step $2$ gives $5/2$, that is $5/4$ of the best.** -/
theorem unit_coefficients :
    balancedStep 1 1 1 1 = 1 ∧ twoTermBound 1 1 1 1 1 = 2 ∧ twoTermBound 1 1 1 1 2 = 5 / 2 ∧
    twoTermBound 1 1 1 1 2 = 5 / 4 * twoTermBound 1 1 1 1 1 := by
  have h1 : balancedStep 1 1 1 1 = 1 := by
    rw [balancedStep]; norm_num
  have h2 : twoTermBound 1 1 1 1 1 = 2 := by
    rw [twoTermBound]; norm_num
  have h3 : twoTermBound 1 1 1 1 2 = 5 / 2 := by
    rw [twoTermBound]; norm_num
  exact ⟨h1, h2, h3, by rw [h2, h3]; norm_num⟩

/-- **For the powers $p = 2$ and $s = 1$, a step twice the best one gives $17/12$ times the best
guarantee.** -/
theorem unequal_powers : excessFactor 2 1 2 = 17 / 12 := by
  rw [excessFactor, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_one]
  norm_num

/-- **The grid of ratio $4$ needs the points $1$, $4$, $16$ to cover $[1, 16]$, and a grid of ratio
$4$ is within the factor $5/4$ of the best step; a grid of ratio $2$ is within $3/(2\sqrt 2)$.** -/
theorem grid_numbers :
    ⌈log (16 / 1) / log 4⌉₊ = 2 ∧ (√4 + 1 / √4) / 2 = 5 / 4 ∧
    (√2 + 1 / √2) / 2 = 3 / (2 * √2) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : log (16 / 1 : ℝ) / log 4 = 2 := by
    rw [div_one, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    have : log (4 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hlog]; norm_num
  · rw [h4]; norm_num
  · have h2 : 0 < √(2 : ℝ) := by positivity
    have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [hsq]

/-- **On the interval $[1, 16]$ the geometric mean $4$ of its ends has the worst-case factor
$17/8$.** -/
theorem interval_numbers : √(1 * 16 : ℝ) = 4 ∧ (√(16 / 1 : ℝ) + √(1 / 16)) / 2 = 17 / 8 := by
  have h16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h116 : √(1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [one_mul, h16], ?_⟩
  rw [div_one, h16, h116]
  norm_num

/-- **When the interval is a single point $a$, the geometric mean is $a$ and the factor is $1$:
the bound is the best one for every $A, B > 0$ with $\eta^* = a$.** -/
theorem single_point {a : ℝ} (ha : 0 < a) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : balancedStep A B 1 1 = a) :
    twoTermBound A B 1 1 (√(a * a)) = twoTermBound A B 1 1 (balancedStep A B 1 1) := by
  have := (one_value_for_an_interval ha le_rfl).2.1 A B hA hB (Or.inl h)
  rw [this, div_self ha.ne', Real.sqrt_one]
  ring

/-- **For $A = 4$ and $B = 1$ the best step is $2$, the geometric mean of the grid points $1$ and
$4$ of ratio $4$, and both of them give $5$, that is $5/4$ of the best guarantee $4$.** -/
theorem geometric_mean_of_neighbours :
    balancedStep 4 1 1 1 = 2 ∧ twoTermBound 4 1 1 1 2 = 4 ∧ twoTermBound 4 1 1 1 1 = 5 ∧
    twoTermBound 4 1 1 1 4 = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [balancedStep, show (1 : ℝ) * 4 / (1 * 1) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  all_goals rw [twoTermBound]; norm_num

open Cslib.MachineLearning.Hedge in
/-- **Hedge with $n \ge 2$ experts, $T \ge 1$ rounds of losses in $[0, 1]$ and a learning rate twice
the tuned one has regret at most $5/4$ times the tuned guarantee $\sqrt{T \log n / 2}$.** -/
theorem hedge_twice_the_tuned_rate {n : ℕ} (hn : 1 < n) (ls : List (Fin n → ℝ))
    (hb : Bounded ls) (hT : 0 < ls.length) (i : Fin n) :
    algLoss (2 * √(8 * log n / ls.length)) ls (fun _ => 1) - expertLoss i ls ≤
      5 / 4 * √(ls.length * log n / 2) := by
  have h := (hedge_learning_rate_off_by_a_factor hn ls hb hT i).1 2 two_pos
  norm_num at h ⊢
  linarith

end CSLibExtTest.MachineLearning.TuningOnAGrid
