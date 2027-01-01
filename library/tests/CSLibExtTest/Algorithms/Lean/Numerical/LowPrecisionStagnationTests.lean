/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.LowPrecisionStagnation
import Mathlib.Tactic.NormNum

/-!
# Tests for stagnation and lost updates in low precision

* With the $8$ significand bits of bf16, the counter that adds one is $100$ after $100$ steps and
  $256$ at every step $n \ge 256$.
* With $8$ significand bits, the float $1/16$ is unchanged by the addition of $1/10000$.
* With $8$ significand bits, stochastic rounding of $1/3$ has mean $1/3$, and rounds $1/3$ up to
  $171/512$ for $u = 1/2$ and down to $85/256$ for $u = 3/4$.

The example on every step $n \ge 256$ assumes $n \ge 256$; every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.LowPrecisionStagnation

open Cslib.Algorithms.Lean.FloatingPoint Cslib.Algorithms.Lean.LowPrecisionStagnation

/-- With $8$ significand bits, the counter is $100$ after $100$ steps. -/
example : counter 8 100 = 100 := by
  rw [counter_eq (by norm_num)]
  norm_num

/-- With $8$ significand bits, the counter is $256$ at every step $n \ge 256$. -/
example (n : ℕ) (hn : 256 ≤ n) : counter 8 n = 256 := by
  rw [counter_eq (by norm_num), min_eq_right (by norm_num; exact_mod_cast hn)]
  norm_num

/-- With $8$ significand bits, the float $1/16$ is unchanged by the addition of $1/10000$. -/
example : fl 8 ((1 : ℝ) / 16 + 1 / 10000) = 1 / 16 := by
  refine fl_add_eq_self (k := -4) ⟨128, -11, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- With $8$ significand bits, stochastic rounding of $1/3$ has mean $1/3$. -/
example : ∫ u in (0 : ℝ)..1, sr 8 (1 / 3) u = 1 / 3 :=
  integral_sr 8 (1 / 3)

-- The exponent of the last place of `1/3` with `8` bits is `-9`.
private lemma ulpExp_third : ulpExp 8 ((1 : ℝ) / 3) = -9 := by
  have h : Int.log 2 |(1 : ℝ) / 3| = -2 := by
    rw [abs_of_pos (by norm_num)]
    have hlo : (-2 : ℤ) ≤ Int.log 2 ((1 : ℝ) / 3) :=
      (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by norm_num)).1 (by norm_num)
    have hhi : Int.log 2 ((1 : ℝ) / 3) < -1 :=
      (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by norm_num)).1 (by norm_num)
    omega
  unfold ulpExp
  rw [h]
  norm_num

/-- With $8$ significand bits, stochastic rounding of $1/3$ gives $171/512$ for $u = 1/2$ and
$85/256$ for $u = 3/4$. -/
example : sr 8 (1 / 3) (1 / 2) = 171 / 512 ∧ sr 8 (1 / 3) (3 / 4) = 85 / 256 := by
  have hfl : ⌊(1 : ℝ) / 3 / 2 ^ (-9 : ℤ)⌋ = 170 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [sr_eq, sr_eq, ulpExp_third, hfl]
  norm_num

end CSLibExtTest.Algorithms.Lean.LowPrecisionStagnation
