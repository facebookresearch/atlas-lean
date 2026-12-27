/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FairBitReleaseGuessingStaircase
import Mathlib.Tactic

/-! # Guessing a secret through a nearly fair public bit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §6.4, Problem 6.7, p. 206. Vadhan asks about best guessing probabilities after side information. Here the side information must be compressed to a nearly fair single bit. -/

namespace FairBitReleaseGuessingStaircaseTest
open MathlibExt.Probability.FairBitReleaseGuessingStaircase

example : readout (1/5) 1 (1/6) = (1/2, 5/6) := by norm_num [readout]

end FairBitReleaseGuessingStaircaseTest
