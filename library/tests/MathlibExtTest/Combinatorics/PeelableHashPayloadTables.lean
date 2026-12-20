/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PeelableHashPayloadTables
import Mathlib.Tactic

/-! # Peelable static payload dictionaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan gives a lookup construction based on an injective hash. The additive cell representation and uniqueness under a peel certificate are derived here. -/

open MathlibExt.Combinatorics.PeelableHashPayloadTables Finset
namespace PeelableHashPayloadTablesTest
-- The first row shares cell one with the second row. With free cell two set to three,
-- payloads 7,5 force pivot values 5,2 in the integer additive group.
private def m : Fin 3 → ℤ := ![5,2,3]
example : readRow m (0,{1}) = 7 ∧ readRow m (1,{2}) = 5 := by decide +kernel
example : Valid ([(0,{1}),(1,{2})] : List (Fin 3 × Finset (Fin 3))) := by simp [Valid]
end PeelableHashPayloadTablesTest
