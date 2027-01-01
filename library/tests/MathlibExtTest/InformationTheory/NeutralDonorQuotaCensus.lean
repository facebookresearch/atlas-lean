/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NeutralDonorQuotaCensus
import Mathlib.Tactic

/-! # Conditional donor census on neutral questions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, two-secret question model, p. 163. Vadhan allows answers from either of two secrets. The fixed donor-quota and exact-lie counting experiment is derived here. -/

namespace NeutralDonorQuotaCensusTest
open MathlibExt.InformationTheory.NeutralDonorQuotaCensus

example : (schedules 3 2 3 1 4 3 2).card = 18 := by
  rw [census]; decide

end NeutralDonorQuotaCensusTest
