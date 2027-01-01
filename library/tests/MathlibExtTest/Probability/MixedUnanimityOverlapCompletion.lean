/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MixedUnanimityOverlapCompletion
import Mathlib.Tactic

/-! # Two-source completion from mixed agreement triples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23; §4.1.1, Definition 4.7, p. 85. Vadhan discusses repeated independent trials and pair collision probabilities. The two labelled mixed-unanimity probes and the classification of their silent labels are proved here. -/

open MathlibExt.Probability.MixedUnanimityOverlapCompletion
namespace MixedUnanimityOverlapCompletionTest
-- Two fair reads and one read of mass one quarter, mutually independent, have labelled triple
-- mass 1/16.
example : triple (1/2) (1/4)=1/16 := by norm_num [triple]
end MixedUnanimityOverlapCompletionTest
