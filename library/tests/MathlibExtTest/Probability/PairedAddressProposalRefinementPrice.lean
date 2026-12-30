/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedAddressProposalRefinementPrice
import Mathlib.Tactic

/-! # Reversal of address pairings under a worst-case sampler objective

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan defines a sampler for mean estimation. The discrete choice of how to enforce equality of proposal probabilities and its robust reversal are derived here. -/

namespace PairedAddressProposalRefinementPriceTest
open MathlibExt.Probability.PairedAddressProposalRefinementPrice

example : bill 8 18 (1/5)=100 ∧ bill 4 22 (1/4)=104 := by norm_num [bill]

end PairedAddressProposalRefinementPriceTest
