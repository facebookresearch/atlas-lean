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

The instances are the permutation `[0, 2, 1, 3]` with a bound. The verifier of NP membership runs
on the encoded instance and an encoded certificate. The certificate `good` records one move,
which exchanges the blocks `[2]` and `[1]` of `[0] ++ [2] ++ [1] ++ [3]` and reaches the identity
`[0, 1, 2, 3]`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

open MetaMathlibExt BitstringEncoding

private abbrev perm (k : ℕ) : SortingByTranspositionsInstance := ([0, 2, 1, 3], k)

private abbrev good : Witness := (4, [0, 1, 2, 3], [([0], [2], [1], [3])])

-- With bound `1` the one move meets the bound exactly, and the certificate is accepted.
private theorem accepted : verifier (bitEncode (perm 1), bitEncode good) = true := by
  decide +kernel

-- The accepted certificate gives a well-formed instance sorted within the bound.
example : WellFormed (perm 1) ∧ SortingByTranspositionsFeasible (perm 1) := by
  have hd : bitDecode (α := SortingByTranspositionsInstance × Witness)
      (delimit (bitEncode (perm 1)) ++ bitEncode good) = some (perm 1, good) :=
    bitDecode_bitEncode (perm 1, good)
  have hc : checks (delimit (bitEncode (perm 1)) ++ bitEncode good) = true := by
    simpa [verifier, hd] using accepted
  exact sound ((checks_iff hd).mp hc)

-- With bound `0` the same certificate is rejected.
example : verifier (bitEncode (perm 0), bitEncode good) = false := by
  decide +kernel

-- With bound `2` the certificate with the one move is also accepted.
example : verifier (bitEncode (perm 2), bitEncode good) = true := by
  decide +kernel

-- A second move with an empty second block is rejected, although its lists chain to the identity:
-- only the check that every block is nonempty rejects it.
example : verifier (bitEncode (perm 2),
    bitEncode ((4, [0, 1, 2, 3], [([0], [2], [1], [3]), ([0, 1], [], [2], [3])]) : Witness)) =
      false := by
  decide +kernel

-- A certificate whose identity list is longer than the permutation is rejected.
example : verifier (bitEncode (perm 1),
    bitEncode ((5, [0, 1, 2, 3, 4], [([0], [2], [1], [3])]) : Witness)) = false := by
  decide +kernel

-- A certificate that does not decode is rejected.
example : verifier (bitEncode (perm 1), [true]) = false := by
  decide +kernel

example : sortingByTranspositionsDec ∈ Cslib.Complexity.NP :=
  sortingByTranspositions_mem_NP

end MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions
