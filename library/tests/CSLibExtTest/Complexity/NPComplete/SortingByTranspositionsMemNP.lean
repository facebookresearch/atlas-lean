/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SortingByTranspositionsMemNP

/-!
# Tests for the NP verifier of SORTING BY TRANSPOSITIONS

The instances are the permutation `[0, 2, 1, 3]` with a bound. The check of NP membership runs on an
instance and a certificate, the list of moves. The certificate `good` has one move, which exchanges
the blocks `[2]` and `[1]` of `[0] ++ [2] ++ [1] ++ [3]` and reaches the identity `[0, 1, 2, 3]`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

private abbrev perm (k : ℕ) : SortingByTranspositionsInstance := ([0, 2, 1, 3], k)

private abbrev good : Moves := [(1, 2, 3)]

-- With bound `1` the one move meets the bound exactly, and the certificate is accepted.
private theorem accepted : check (perm 1, good) = true := by
  decide +kernel

-- The accepted certificate gives a well-formed instance sorted within the bound.
example : WellFormed (perm 1) ∧ SortingByTranspositionsFeasible (perm 1) :=
  ⟨(check_iff.1 accepted).1, good, (check_iff.1 accepted).2⟩

-- With bound `0` the same certificate is rejected.
example : check (perm 0, good) = false := by
  decide +kernel

-- With bound `2` the certificate with the one move is also accepted.
example : check (perm 2, good) = true := by
  decide +kernel

-- A second move with an empty second block is rejected, although it leaves the identity unchanged:
-- only the check that every move is valid rejects it.
example : check (perm 2, [(1, 2, 3), (2, 2, 3)]) = false := by
  decide +kernel

example : run [(1, 2, 3), (2, 2, 3)] [0, 2, 1, 3] = [0, 1, 2, 3] := by
  decide +kernel

-- Without a move the identity is not reached.
example : check (perm 1, []) = false := by
  decide +kernel

-- A list that is not a permutation is rejected: here `1` is missing.
example : check (([0, 2, 2, 3], 1), []) = false := by
  decide +kernel

-- The identity needs no move, and a list with only one entry is not well-formed.
example : check (([0, 1, 2, 3], 0), []) = true ∧ check (([0], 0), []) = false := by
  decide +kernel

example : sortingByTranspositionsDec ∈ Cslib.Complexity.NP :=
  sortingByTranspositions_mem_NP

end MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions
