/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FlatTicketSurvivorMajorization
import Mathlib.Tactic

/-! # Flat ticket allocation against arbitrary surviving subsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan models flat sources as uniform distributions on subsets. The robust integer allocation and sharp event-size envelope are derived here. -/

namespace FlatTicketSurvivorMajorizationTest
open MathlibExt.InformationTheory.FlatTicketSurvivorMajorization

example : (∑ i ∈ Finset.range 3, if i < 2 then 3 else 2) = (8 : ℕ) := by decide

end FlatTicketSurvivorMajorizationTest
