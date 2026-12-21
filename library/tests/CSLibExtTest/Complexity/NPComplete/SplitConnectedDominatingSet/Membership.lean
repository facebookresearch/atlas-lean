/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSet.Membership
meta import all CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSet.Membership
meta import MathlibExt.Computability.BinaryNatEncoding
meta import MathlibExt.Computability.Complexity

/-!
# CONNECTED DOMINATING SET ON SPLIT GRAPHS membership tests

Checks the public membership theorem and runs the executable bitstring verifier directly on
concrete accepting and rejecting certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.SplitConnectedDominatingSet.Membership

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)
open MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet
open Computability (encodeNat)

-- The public theorem has the expected signature.
example : splitConnectedDominatingSetDec ∈ Cslib.Complexity.NP :=
  splitConnectedDominatingSet_mem_NP

private meta def cert (c s : List Bool) (slack : ℕ) (E : List (ℕ × ℕ)) : List Bool :=
  delimit c ++ (delimit s ++ (delimit (encodeNat slack) ++ unaryEdges E))

private meta def runCheck (i : SplitConnectedDominatingSetInstance) (w : List Bool) : Bool :=
  checkT (delimit (bitEncode i) ++ w)

-- Accepting: single vertex with no edges and bound 1.
#guard runCheck (1, [], 1) (cert [true] [true] 0 []) = true

-- Accepting: single edge on 2 vertices, clique `{0, 1}`, connected dominating set `{0}` of size 1.
#guard runCheck (2, [(0, 1)], 1) (cert [true, true] [true, false] 0 [(0, 1)]) = true

-- Accepting: 3-vertex path `0 - 1 - 2` (split with clique `{0, 1}`, independent `{2}`),
-- connected dominating set `{1}` of size 1 with bound 2 (`slack = 1`).
#guard runCheck (3, [(0, 1), (1, 2)], 2)
    (cert [true, true, false] [false, true, false] 1 [(0, 1), (1, 2)]) = true

-- Rejecting: disconnected dominating set `{0, 2}` on the 3-vertex path `0 - 1 - 2`.
#guard runCheck (3, [(0, 1), (1, 2)], 2)
    (cert [true, true, false] [true, false, true] 0 [(0, 1), (1, 2)]) = false

-- Rejecting: `{0}` does not dominate vertex `2` on the 3-vertex path `0 - 1 - 2`.
#guard runCheck (3, [(0, 1), (1, 2)], 2)
    (cert [true, true, false] [true, false, false] 1 [(0, 1), (1, 2)]) = false

-- Rejecting: `C = {0}` leaves edge `(1, 2)` inside the complement on `0 - 1 - 2`.
#guard runCheck (3, [(0, 1), (1, 2)], 2)
    (cert [true, false, false] [false, true, false] 1 [(0, 1), (1, 2)]) = false

-- Rejecting: `C = {0, 2}` is not a clique on `0 - 1 - 2`.
#guard runCheck (3, [(0, 1), (1, 2)], 2)
    (cert [true, false, true] [false, true, false] 1 [(0, 1), (1, 2)]) = false

-- Rejecting: non-split 4-cycle `C_4` with candidate clique `{0, 1}`.
#guard runCheck (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)
    (cert [true, true, false, false] [true, true, false, false] 0
      [(0, 1), (1, 2), (2, 3), (3, 0)]) = false

-- Rejecting: bound `K = 0` violates `0 < K`.
#guard runCheck (2, [(0, 1)], 0) (cert [true, true] [true, false] 0 [(0, 1)]) = false

-- Rejecting: self-loop `(0, 0)`.
#guard runCheck (2, [(0, 0)], 1) (cert [true, false] [true, false] 0 [(0, 0)]) = false

-- Rejecting: duplicate edge `[(0, 1), (0, 1)]`.
#guard runCheck (2, [(0, 1), (0, 1)], 1)
    (cert [true, true] [true, false] 0 [(0, 1), (0, 1)]) = false

-- Rejecting: malformed undecodable instance bitstring `[true]`.
#guard checkT (delimit [true] ++ cert [true] [true] 0 []) = false

end CSLibExtTest.Complexity.NPComplete.SplitConnectedDominatingSet.Membership
