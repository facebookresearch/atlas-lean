/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TwoHitCutExtractor
import Mathlib.Tactic

/-! # Balanced pair reports across a hidden cut

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3, §6.1.1, pp. 167–168. Vadhan describes independent bits with a single common unknown bias. The finite two-mark condition and its optimal throughput are proved here. -/

namespace TwoHitCutExtractorTest
open MathlibExt.Combinatorics.TwoHitCutExtractor

example : ∃ f, fair 8 f ∧ ∀ b, triangleCount f 8 b = 12 := by
  simpa using (throughput 4).2

end TwoHitCutExtractorTest
