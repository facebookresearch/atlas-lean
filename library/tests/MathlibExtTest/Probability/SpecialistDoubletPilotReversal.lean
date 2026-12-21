/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SpecialistDoubletPilotReversal
import Mathlib.Tactic

/-! # Parity reversals when purchasing extra votes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science, vol. 7, published December 2012 version, §2.2.3, pp. 22–23. Vadhan uses repeated trials for decision error reduction. These two alternative purchases use unequal reliabilities and are compared after every pilot horizon. -/

namespace SpecialistDoubletPilotReversalTest
open MathlibExt.Probability.SpecialistDoubletPilotReversal

example : score 0 2 (5/2) true > score 0 2 (5/2) false ∧
    score 1 2 (5/2) true < score 1 2 (5/2) false := by
  norm_num [score,Finset.sum_range_succ,Nat.choose]

end SpecialistDoubletPilotReversalTest
