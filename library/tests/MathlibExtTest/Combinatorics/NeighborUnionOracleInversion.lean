/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NeighborUnionOracleInversion
import Mathlib.Tactic

/-! # Reconstructing right-neighborhood multiplicities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, Definition 4.3, p. 82; §4.5, Problem 4.10(1), p. 126. Vadhan defines vertex expansion using neighborhood cardinalities. The identification theorem given all labeled subset queries is proved here. -/

open MathlibExt.Combinatorics.NeighborUnionOracleInversion
namespace NeighborUnionOracleInversionTest
-- Three right vertices, with the two nonisolated ones sharing a single left neighbor.
private def P (r : Fin 3) : Finset Bool := if r=0 then ∅ else {true}
example : cover P {true}=2 ∧ hist P {true}=2 ∧ hist P ∅=1 := by decide +kernel
end NeighborUnionOracleInversionTest
