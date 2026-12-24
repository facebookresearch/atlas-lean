/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.HorizontalAutoscaling
import Mathlib.Tactic.NormNum

/-!
# Tests for the replica target from an average metric

The tests compute the two examples (four replicas at twice and at half the target), the same
examples with the measured values `0.2` and `0.05` against the desired value `0.1`, a case that
rounds up, and the degenerate cases of a zero or negative quotient and of a zero target.
-/

namespace CSLibExtTest.ComputerScience.HorizontalAutoscalingTest

open _root_.HorizontalAutoscaling

-- Four replicas at twice the target give eight, and at half the target give two.
example {t : ℝ} (ht : 0 < t) : replicaTarget 4 (2 * t) t = 8 := replicaTarget_two_mul 4 ht

example {t : ℝ} (ht : 0 < t) : replicaTarget 4 (t / 2) t = 2 := replicaTarget_div_two 4 ht

-- The same examples with explicit values: measured `0.2` or `0.05`, desired `0.1`.
example : replicaTarget 4 0.2 0.1 = 8 := by
  rw [replicaTarget, show ((4 : ℕ) : ℝ) * 0.2 / 0.1 = ((8 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

example : replicaTarget 4 0.05 0.1 = 2 := by
  rw [replicaTarget, show ((4 : ℕ) : ℝ) * 0.05 / 0.1 = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

-- Three replicas at `1.1` times the target: `3.3` rounds up to four.
example : replicaTarget 3 1.1 1 = 4 := by
  rw [replicaTarget, Nat.ceil_eq_iff (by norm_num)]
  norm_num

-- Five replicas at half the target give three: the half is rounded up.
example {t : ℝ} (ht : 0 < t) : replicaTarget 5 (t / 2) t = 3 := replicaTarget_div_two 5 ht

-- The degenerate cases: a negative average, no replicas, and a zero target all give zero.
example : replicaTarget 4 (-1) 1 = 0 := by
  rw [replicaTarget, Nat.ceil_eq_zero]
  norm_num

example (a t : ℝ) : replicaTarget 0 a t = 0 := by
  simp [replicaTarget]

example (n : ℕ) (a : ℝ) : replicaTarget n a 0 = 0 := by
  simp [replicaTarget]

end CSLibExtTest.ComputerScience.HorizontalAutoscalingTest
