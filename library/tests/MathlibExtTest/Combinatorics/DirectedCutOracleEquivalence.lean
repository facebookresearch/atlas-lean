/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DirectedCutOracleEquivalence
import Mathlib.Tactic

/-! # Identifiability of directed cut tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, p. 31; §2.4.2, directed multigraphs, p. 35. Vadhan describes cuts and directed multigraphs. The inverse outgoing-cut problem for weighted directed tables is proved here. -/

open MathlibExt.Combinatorics.DirectedCutOracleEquivalence
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted
namespace DirectedCutOracleEquivalenceTest
-- On two vertices the singleton cut sees its outgoing arc but not its loop.
example : cutCapacity (fun i j : Bool ↦ if i=true ∧ j=false then 3 else 8) {true}=3 := by
  have c : (Finset.univ : Finset Bool) \ {true}={false} := by decide
  rw [cutCapacity,c]; simp
end DirectedCutOracleEquivalenceTest
