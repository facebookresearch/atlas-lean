/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.LossScaling
import Mathlib.Tactic.NormNum

/-!
# Tests for loss scaling

* In binary16, with precision $11$ and smallest last-place exponent $-24$, rounding to nearest, ties
  to even, gives $0$ exactly for $|x| \le 2^{-25}$.
* With the loss scale $2^{16}$, the rounding of $2^{16} x$ is $0$ exactly for $|x| \le 2^{-41}$.
* With the largest finite number of binary16, $65504$, and the loss scale $2^{16}$, the scaled value
  is at most $65504$ in absolute value exactly for $|x| \le 65504/65536$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace CSLibExtTest.Algorithms.Lean.Numerical.LossScaling

open Cslib.Algorithms.Lean.FloatingPoint.IEEE Cslib.Algorithms.Lean.FloatingPoint.LossScaling

/-- In binary16, rounding to nearest, ties to even, gives $0$ exactly for $|x| \le 2^{-25}$. -/
example (x : ℝ) : RoundingMode.nearestEven.round 11 (-24) x = 0 ↔ |x| ≤ 2 ^ (-25 : ℤ) := by
  rw [round_nearestEven_eq_zero_iff (by norm_num)]
  norm_num

/-- With the loss scale $2^{16}$, the rounding of $2^{16} x$ in binary16 is $0$ exactly for
$|x| \le 2^{-41}$. -/
example (x : ℝ) :
    RoundingMode.nearestEven.round 11 (-24) ((2 : ℝ) ^ (16 : ℤ) * x) = 0 ↔
      |x| ≤ 2 ^ (-41 : ℤ) := by
  rw [round_two_zpow_mul, mul_eq_zero, or_iff_right (by positivity),
    round_nearestEven_eq_zero_iff (by norm_num)]
  norm_num

/-- With the largest finite number of binary16, $65504$, and the loss scale $2^{16}$, the scaled
value is at most $65504$ in absolute value exactly for $|x| \le 65504/65536$. -/
example (x : ℝ) :
    let F : BinaryFormat :=
      { prec := 11, qmin := -24, qmax := 5, one_le_prec := by norm_num,
        qmin_le_qmax := by norm_num }
    F.maxFinite = 65504 ∧ (|(2 : ℝ) ^ (16 : ℤ) * x| ≤ F.maxFinite ↔ |x| ≤ 65504 / 65536) := by
  intro F
  have hM : F.maxFinite = 65504 := by
    simp only [BinaryFormat.maxFinite, F]
    norm_num
  refine ⟨hM, ?_⟩
  rw [hM, abs_mul, abs_of_pos (by positivity), le_div_iff₀ (by norm_num)]
  norm_num
  constructor <;> intro h <;> linarith

end CSLibExtTest.Algorithms.Lean.Numerical.LossScaling
