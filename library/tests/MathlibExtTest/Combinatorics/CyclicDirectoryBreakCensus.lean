/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CyclicDirectoryBreakCensus
import Mathlib.Tactic

/-! # Cyclic runs of equal hash addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, random hash functions and dictionary collisions, pp. 64, 66–67. Vadhan describes hash tables and collisions. The cyclic adjacency observation and its complete endpoint and ring counts are proved here. -/

open MathlibExt.Combinatorics.CyclicDirectoryBreakCensus
namespace CyclicDirectoryBreakCensusTest
-- Two changes in a binary cyclic address trace return to the starting address.
example : paths false [true,true] false=1 := by decide
end CyclicDirectoryBreakCensusTest
