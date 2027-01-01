/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NestedTicketVarianceMaximum
import Mathlib.Tactic

/-! # Worst second moment of dependent inclusion tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp. 68–69. Vadhan controls averaging variance under independence conditions. The extremum here allows arbitrary dependence while keeping the inclusion frequencies fixed. -/

open MathlibExt.Probability.NestedTicketVarianceMaximum Finset
namespace NestedTicketVarianceMaximumTest
-- Assign both unit-weight items to the first of two tickets. Their individual inclusion
-- counts are one; the squared total is four on the first ticket and zero on the second.
example : moment (fun _ : Bool ↦ prefixIdx 2 1) (fun _ ↦ 1)=4 := by
  norm_num [moment,prefixIdx,Fin.sum_univ_two,Fintype.sum_bool]
end NestedTicketVarianceMaximumTest
