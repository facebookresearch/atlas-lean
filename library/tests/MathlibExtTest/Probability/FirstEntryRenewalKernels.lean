/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstEntryRenewalKernels
import Mathlib.Tactic

/-! # Finite-time first-entry renewal equations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and the row transition matrix, pp. 35–36. Vadhan defines a half-probability hitting threshold. The time-and-site decomposition, triangular inversion and uniqueness for a target set are derived here. -/

open MathlibExt.Probability.FirstEntryRenewalKernels Finset
namespace FirstEntryRenewalKernelsTest
-- State true is absorbing and false enters true with chance 1/2 at each step. By time
-- three the true mass is 7/8, but exactly 1/8 of paths enter it for the first time then.
private noncomputable def P (i j : Bool) : ℝ := if i then (if j then 1 else 0) else 1/2
example : (Matrix.of P ^ 3) false true = 7/8 ∧ entry P {true} 3 false true = 1/8 := by
  norm_num [pow_succ, Matrix.mul_apply, Matrix.one_apply,entry,P,Fintype.sum_bool]
example : entry P {true} 0 true true = 1 ∧ entry P {true} 2 true true = 0 := by simp [entry]
end FirstEntryRenewalKernelsTest
