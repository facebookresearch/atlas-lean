/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LinearHashTranscriptFibers
import Mathlib.Tactic

/-! # Linear hash prediction on a transcript fiber

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64 and Construction 3.23 and Proposition 3.24, p. 65. Vadhan proves pairwise independence of scalar affine hashes. This conditional law for a finite field-linear seed and arbitrary consistent linear transcript is derived here. -/

open MathlibExt.Probability.LinearHashTranscriptFibers Finset
namespace LinearHashTranscriptFibersTest
-- Over the field of three elements, observing the sum of two seed coordinates leaves
-- three seeds. A first-coordinate probe takes each value once; the sum itself is forced.
example : #{p : ZMod 3 × ZMod 3 | p.1+p.2=1} = 3 ∧
    (∀ a : ZMod 3, #{p : ZMod 3 × ZMod 3 | p.1+p.2=1 ∧ p.1=a} = 1) := by decide +kernel
end LinearHashTranscriptFibersTest
