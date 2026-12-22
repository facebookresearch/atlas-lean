/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinBisectionMemNP

/-!
# Tests for the MINIMUM BISECTION verifier

The exceptional edge list pays for a forced crossing. The partial sides need not enumerate
isolated vertices. Reversing the same edge does not give a valid second edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinBisectionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinBisection

private def accepts (i : MinBisectionInstance) (c : Certificate) : Bool :=
  verify (bitEncode i, bitEncode c)

example : accepts (2, [(0, 1)], 1) ([], [], [(0, 1)]) = true := by decide
example : accepts (2, [(0, 1)], 0) ([], [], [(0, 1)]) = false := by decide
example : accepts (2, [(0, 1)], 0) ([0, 1], [], []) = false := by decide
example : accepts (4, [(0, 1), (1, 0)], 0) ([0, 1], [], []) = false := by decide
example : accepts (4, [(0, 1), (1, 2)], 0) ([0, 1], [1, 2], []) = false := by decide
example : accepts (3, [], 0) ([], [], []) = false := by decide
example : accepts (0, [], 0) ([], [], []) = true := by decide
example : verify ([], []) = false := by decide

-- The noncanonical payload `[false]` decodes to two. Its normalised tail encodes one.
example : verify (delimit [false] ++ bitEncode (([(0, 1)], 1) : List (ℕ × ℕ) × ℕ),
    bitEncode (([0], [1], [(0, 1)]) : Certificate)) = true := by decide

-- A constant-size certificate suffices even when almost all vertices are isolated.
example : minBisectionDec (bitEncode ((2 ^ 60, [(0, 1)], 0) : MinBisectionInstance)) = true := by
  classical
  simp only [minBisectionDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hw : WellFormed (2 ^ 60, [(0, 1)], 0) := by unfold WellFormed; decide
  exact ⟨hw, extend (A := [0, 1]) (B := []) (C := []) hw (by unfold Valid; decide)⟩

example : minBisectionDec ∈ Cslib.Complexity.NP := minBisection_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinBisectionMemNP
