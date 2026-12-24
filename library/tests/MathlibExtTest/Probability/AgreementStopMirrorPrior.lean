/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AgreementStopMirrorPrior
import Mathlib.Tactic

/-! # Mirror balance from consecutive-agreement stopping depths

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, §2.2.3, Theorem 2.21,
p. 22. Vadhan discusses independent repetition for decision error. The finite tests of orientation
balance under a shared latent bias are local. -/

namespace AgreementStopMirrorPriorTest
open MathlibExt.Probability.AgreementStopMirrorPrior

example : joint false 0 (1 / 4) = 1 / 16 ∧ joint true 0 (1 / 4) = 3 / 64 := by
  norm_num [joint]

end AgreementStopMirrorPriorTest
