/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CoupledRingTicketMoveBills
import Mathlib.Tactic

/-! # Exact joint move bills for finite ticket sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan models a flat source by uniform finite sampling. The capped two-ring relocation and the fixed-bill profile count are derived here. -/

namespace CoupledRingTicketMoveBillsTest
open MathlibExt.InformationTheory.CoupledRingTicketMoveBills

example : fits (fun _ ↦ 0) (fun _ ↦ 5) (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 5) (fun _ ↦ 3) 21 := by
  norm_num [fits,Finset.sum_const]

end CoupledRingTicketMoveBillsTest
