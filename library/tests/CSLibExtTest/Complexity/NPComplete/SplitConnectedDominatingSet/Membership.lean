/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSet.Membership
meta import all CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSet.Membership

/-!
# CONNECTED DOMINATING SET ON SPLIT GRAPHS membership tests

Checks the public membership theorem, rejection of a malformed input and the decoded verifier
on concrete clique and dominating-set masks.
-/

namespace CSLibExtTest.Complexity.NPComplete.SplitConnectedDominatingSet.Membership

open MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet

-- The public theorem has the expected signature.
example : splitConnectedDominatingSetDec ∈ Cslib.Complexity.NP :=
  splitConnectedDominatingSet_mem_NP

-- Accepting: single vertex with no edges and bound 1.
#guard check (1, [], 1) ([true], [true]) = true

-- Accepting: single edge on 2 vertices, clique `{0, 1}`, connected dominating set `{0}` of size 1.
#guard check (2, [(0, 1)], 1) ([true, true], [true, false]) = true

-- Accepting: the singleton dominating set can lie outside the given clique.
#guard check (2, [(0, 1)], 1) ([true, false], [false, true]) = true

-- Accepting: 3-vertex path `0 - 1 - 2` (split with clique `{0, 1}`, independent `{2}`),
-- connected dominating set `{1}` of size 1 with bound 2.
#guard check (3, [(0, 1), (1, 2)], 2) ([true, true, false], [false, true, false]) = true

-- Accepting: the two selected independent vertices reach one another through the clique.
#guard check (4, [(0, 1), (1, 2), (2, 3)], 4)
    ([false, true, true, false], [true, true, true, true]) = true

-- Rejecting: disconnected dominating set `{0, 2}` on the 3-vertex path `0 - 1 - 2`.
#guard check (3, [(0, 1), (1, 2)], 2) ([true, true, false], [true, false, true]) = false

-- Rejecting: `{0}` does not dominate vertex `2` on the 3-vertex path `0 - 1 - 2`.
#guard check (3, [(0, 1), (1, 2)], 2) ([true, true, false], [true, false, false]) = false

-- Rejecting: `C = {0}` leaves edge `(1, 2)` inside the complement on `0 - 1 - 2`.
#guard check (3, [(0, 1), (1, 2)], 2) ([true, false, false], [false, true, false]) = false

-- Rejecting: `C = {0, 2}` is not a clique on `0 - 1 - 2`.
#guard check (3, [(0, 1), (1, 2)], 2) ([true, false, true], [false, true, false]) = false

-- Rejecting: non-split 4-cycle `C_4` with candidate clique `{0, 1}`.
#guard check (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)
    ([true, true, false, false], [true, true, false, false]) = false

-- Rejecting: bound `K = 0` violates `0 < K`.
#guard check (2, [(0, 1)], 0) ([true, true], [true, false]) = false

-- Rejecting: the selected set exceeds a positive bound.
#guard check (2, [(0, 1)], 1) ([true, true], [true, true]) = false

-- Rejecting: an empty selection, even when there are no vertices to dominate.
#guard check (0, [], 1) ([], []) = false

-- Rejecting: a mask of the wrong length.
#guard check (1, [], 1) ([], [true]) = false
#guard check (1, [], 1) ([true], [true, false]) = false

-- Rejecting: self-loop `(0, 0)`.
#guard check (2, [(0, 0)], 1) ([true, false], [true, false]) = false

-- Rejecting: duplicate edge `[(0, 1), (0, 1)]`.
#guard check (2, [(0, 1), (0, 1)], 1) ([true, true], [true, false]) = false

-- Rejecting: a reversed pair or an out-of-range endpoint.
#guard check (2, [(0, 1), (1, 0)], 1) ([true, true], [true, false]) = false
#guard check (1, [(0, 1)], 1) ([true], [true]) = false

-- Rejecting: malformed undecodable instance bitstring `[true]`.
example : splitConnectedDominatingSetDec [true] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.SplitConnectedDominatingSet.Membership
