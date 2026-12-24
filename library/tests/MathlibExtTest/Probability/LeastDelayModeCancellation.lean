/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LeastDelayModeCancellation
import Mathlib.Tactic

/-! # Least delay for cancelling a negative walk mode

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and walk eigenvalues, pp. 37–39. Vadhan uses the spectrum to analyze walk convergence. This clock is chosen independently to cancel one specified eigenmode, not to sample an entire stationary law. -/

open MathlibExt.Probability.LeastDelayModeCancellation
namespace LeastDelayModeCancellationTest
-- A deterministic flip negates the signed Boolean state. A fair choice between
-- observing now and after one step cancels the mode without waiting a full step.
private def P (i j : Bool) : ℝ := if i=j then 0 else 1
private def f (b : Bool) : ℝ := if b then 1 else -1
example (b : Bool) : (evolve P f 0 b+evolve P f 1 b)/2=0 := by
  cases b <;> norm_num [evolve,P,f,Fintype.sum_bool]
end LeastDelayModeCancellationTest
