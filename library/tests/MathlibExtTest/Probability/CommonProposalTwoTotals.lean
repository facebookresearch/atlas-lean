/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonProposalTwoTotals
import Mathlib.Tactic

/-! # One importance proposal for two possible totals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite averages, p. 24; §2.3.3, sampling through components, pp. 29–30. Vadhan considers finite averages and sampling a tagged union. The two-target robust proposal and its exact variance certificate are proved here. -/

open MathlibExt.Probability.CommonProposalTwoTotals
namespace CommonProposalTwoTotalsTest
-- Proportional contributions and proposal give a zero-variance report.
example : risk (fun _ : Unit ↦ 3) (fun _ ↦ 1)=0 := by norm_num [risk]
end CommonProposalTwoTotalsTest
