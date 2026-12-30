/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RationalTaylorRecurrence
public import Mathlib.Tactic.ComputeDegree

/-!
# Tests for the denominator recurrence of a rational generating function

The coefficients of $z/(1 - z - z^2)$ satisfy the Fibonacci recurrence from index $2$ on. For
$1/(1 - z)$ at $n = 0 = \deg 1$ the sum is $u_0 = 1$, so the condition $n > \deg A$ is needed.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Complex.RationalTaylorRecurrence

open Polynomial _root_.Complex Finset

-- The denominator `1 - z - z²` of the Fibonacci generating function `z / (1 - z - z²)`.
private noncomputable abbrev fibDen : ℂ[X] := 1 - X - X ^ 2

private theorem fibDen_eval_zero : fibDen.eval 0 ≠ 0 := by simp [fibDen]

private theorem fibDen_natDegree : fibDen.natDegree = 2 := by
  unfold fibDen
  compute_degree!

-- The coefficients of `z / (1 - z - z²)` satisfy the Fibonacci recurrence from index 2 on.
example (n : ℕ) (hn : 2 ≤ n) :
    wimanTaylorCoefficient (fun z => (X : ℂ[X]).eval z / fibDen.eval z) n =
      wimanTaylorCoefficient (fun z => (X : ℂ[X]).eval z / fibDen.eval z) (n - 1) +
        wimanTaylorCoefficient (fun z => (X : ℂ[X]).eval z / fibDen.eval z) (n - 2) := by
  have h := sum_coeff_mul_wimanTaylorCoefficient_div_eq_zero (A := X) fibDen_eval_zero
    (n := n) (coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X]; omega))
  rw [fibDen_natDegree, show min 2 n + 1 = 3 by omega] at h
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  have c0 : fibDen.coeff 0 = 1 := by simp [fibDen]
  have c1 : fibDen.coeff 1 = -1 := by simp [fibDen, coeff_X, coeff_one]
  have c2 : fibDen.coeff 2 = -1 := by simp [fibDen, coeff_X, coeff_one]
  rw [c0, c1, c2] at h
  simp only [Nat.sub_zero] at h
  linear_combination h

-- The hypothesis `n > deg A` is needed: for `1 / (1 - z)` at `n = 0 = deg 1` the sum is
-- `u₀ = 1`.
example : ∑ j ∈ range (min (1 - X : ℂ[X]).natDegree 0 + 1),
    (1 - X : ℂ[X]).coeff j *
      wimanTaylorCoefficient (fun z => (1 : ℂ[X]).eval z / (1 - X : ℂ[X]).eval z) (0 - j) = 1 := by
  simp [wimanTaylorCoefficient]

end MathlibExtTest.Analysis.Complex.RationalTaylorRecurrence
