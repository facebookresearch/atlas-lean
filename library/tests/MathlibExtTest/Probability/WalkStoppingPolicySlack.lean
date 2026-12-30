/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WalkStoppingPolicySlack
import Mathlib.Tactic

/-! # Stopping-policy loss on finite walks

Sources: T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2 (Finite horizon problems),
opening section, equation (1) and the paragraph after it (not read; unverified), for the
finite-horizon backward-induction value and the optimality of stopping when stopping is at least as
good as continuing. Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, p. 36, for the random-walk transition matrix. The exact
on-policy slack decomposition is derived here. -/

open MathlibExt.Probability.WalkStoppingPolicySlack Finset
namespace WalkStoppingPolicySlackTest
-- With two steps remaining, waiting one step earns five while waiting until the terminal
-- date earns only one. The never-stop policy loses four, not the sum of all offered rewards.
private def P (_ _ : Unit) : ℝ := 1
private def g (n : ℕ) (_ : Unit) : ℝ := if n=1 then 5 else 1
example : value P g 2 () = 5 ∧ assess P g (fun _ _ ↦ false) 2 () = (1,4) := by
  norm_num [value,assess,P,g]
end WalkStoppingPolicySlackTest
