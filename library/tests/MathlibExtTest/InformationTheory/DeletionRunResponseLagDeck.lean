/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DeletionRunResponseLagDeck
import Mathlib.Tactic

/-! # Run changes after independent deletions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, indexed words and coordinate disagreements, pp. 132–134; §2.3.1, independent sampling, p. 24. Vadhan uses relative Hamming distance and independent sampling. The deletion experiment and its lag-inventory inverse are proved here. -/

open MathlibExt.InformationTheory.DeletionRunResponseLagDeck
namespace DeletionRunResponseLagDeckTest
example : changes (fun i ↦ decide (i=0)) 2 (1/2)=1/4 := by
  norm_num [changes,Finset.sum_range_succ]
end DeletionRunResponseLagDeckTest
