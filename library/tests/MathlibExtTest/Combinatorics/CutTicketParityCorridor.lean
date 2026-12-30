/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CutTicketParityCorridor
import Mathlib.Tactic

/-! # Cyclic consistency of cut-ticket inventories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, p. 31. Vadhan defines cuts by separated endpoints. The finite-ticket realization problem with prescribed edge multiplicities is derived here. -/

namespace CutTicketParityCorridorTest
open MathlibExt.Combinatorics.CutTicketParityCorridor

example : window 5 [3,2,1]=(0,4) := by decide

end CutTicketParityCorridorTest
