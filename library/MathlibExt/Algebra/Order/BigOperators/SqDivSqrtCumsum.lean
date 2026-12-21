/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity.Finset

/-!
# The AdaGrad summation bound

For real sequences `g t i` (`i : Fin d`),
`∑ t < T, ∑ i, g t i ^ 2 / √(∑ k ≤ t, g k i ^ 2) ≤ 2 * ∑ i, √(∑ t < T, g t i ^ 2)`.
Coordinatewise this is the classical bound `∑ t, a t / √(S t) ≤ 2 √(S T)` for partial sums
`S t` of nonnegative `a t`, used in the analysis of adaptive gradient methods.

## Main results

* `Finset.sum_sum_sq_div_sqrt_cumsum_le`
-/

@[expose] public section

open Finset

namespace Finset

/-- `∑ t ∈ range T, ∑ i, g t i ^ 2 / √(∑ k ∈ range (t + 1), g k i ^ 2) ≤
2 * ∑ i, √(∑ t ∈ range T, g t i ^ 2)`. -/
theorem sum_sum_sq_div_sqrt_cumsum_le (d T : ℕ) (g : ℕ → Fin d → ℝ) :
    (∑ t ∈ Finset.range T, ∑ i : Fin d,
      (g t i) ^ 2 / Real.sqrt (∑ k ∈ Finset.range (t + 1), (g k i) ^ 2))
      ≤ 2 * ∑ i : Fin d, Real.sqrt (∑ t ∈ Finset.range T, (g t i) ^ 2) := by
  have increment (S x : ℝ) (hS : 0 ≤ S) (hx : 0 ≤ x) :
      x / Real.sqrt (S + x) ≤
        2 * (Real.sqrt (S + x) - Real.sqrt S) := by
    have hsum : 0 ≤ S + x := add_nonneg hS hx
    by_cases hzero : S + x = 0
    · have hS0 : S = 0 := by linarith
      have hx0 : x = 0 := by linarith
      simp [hS0, hx0]
    · have hpos : 0 < S + x := lt_of_le_of_ne hsum (Ne.symm hzero)
      have hrpos : 0 < Real.sqrt (S + x) := Real.sqrt_pos.2 hpos
      have hrsq : (Real.sqrt (S + x)) ^ 2 = S + x := Real.sq_sqrt hsum
      have hssq : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
      have hord : Real.sqrt S ≤ Real.sqrt (S + x) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right hx)
      apply (div_le_iff₀ hrpos).2
      nlinarith
  have scalar (a : ℕ → ℝ) (n : ℕ) :
      (∑ t ∈ Finset.range n,
        (a t) ^ 2 / Real.sqrt (∑ k ∈ Finset.range (t + 1), (a k) ^ 2))
        ≤ 2 * Real.sqrt (∑ t ∈ Finset.range n, (a t) ^ 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hS : 0 ≤ ∑ t ∈ Finset.range n, (a t) ^ 2 := by positivity
      have hx : 0 ≤ (a n) ^ 2 := sq_nonneg _
      rw [sum_range_succ]
      calc
        (∑ t ∈ Finset.range n,
              (a t) ^ 2 / Real.sqrt (∑ k ∈ Finset.range (t + 1), (a k) ^ 2)) +
            (a n) ^ 2 /
              Real.sqrt (∑ k ∈ Finset.range (n + 1), (a k) ^ 2) ≤
            2 * Real.sqrt (∑ t ∈ Finset.range n, (a t) ^ 2) +
              (a n) ^ 2 /
                Real.sqrt (∑ k ∈ Finset.range (n + 1), (a k) ^ 2) :=
          by gcongr
        _ ≤ 2 * Real.sqrt ((∑ t ∈ Finset.range n, (a t) ^ 2) + (a n) ^ 2) := by
          rw [sum_range_succ]
          linarith [increment (∑ t ∈ Finset.range n, (a t) ^ 2) ((a n) ^ 2) hS hx]
        _ = 2 * Real.sqrt (∑ t ∈ Finset.range (n + 1), (a t) ^ 2) := by
          rw [sum_range_succ]
  rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => scalar (fun t => g t i) T

end Finset
