/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConnectedDominatingSetFourRegularMemNP

/-! # Tests for the 4-regular connected domination verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetFourRegular

open MetaMathlibExt.BitstringEncoding

private def edges : Pairs :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private def table : Rows :=
  [(0, [1, 2, 3, 4]), (1, [0, 2, 3, 4]), (2, [0, 1, 3, 4]),
    (3, [0, 1, 2, 4]), (4, [0, 1, 2, 3])]

private def runCheck (k : ℕ) (D : Pairs) (R : Rows) : Bool :=
  verify (bitEncode ((5, edges, k) : ConnectedDominatingSet.ConnectedDominatingSetInstance),
    bitEncode ((0, D, R) : Cert))

-- One vertex dominates the complete graph. With two selections the second can use the first
-- as parent, but cannot meet the strict descent test with an equal depth.
example : runCheck 1 [(0, 0)] table = true := by decide +kernel
example : runCheck 2 [(0, 0), (1, 1)] table = true := by decide +kernel
example : runCheck 2 [(0, 0), (1, 0)] table = false := by decide +kernel
example : runCheck 1 [(0, 0), (1, 1)] table = false := by decide +kernel
example : runCheck 0 [(0, 0)] table = false := by decide +kernel

-- A repeated neighbor cannot inflate a degree, nor can a missing row hide a vertex.
example : runCheck 1 [(0, 0)] ((0, [1, 2, 3, 3]) :: table.tail) = false := by decide +kernel
example : runCheck 1 [(0, 0)] table.tail = false := by decide +kernel
example : runCheck 1 [(0, 0)] ((0, [0, 1, 2, 3]) :: table.tail) = false := by decide +kernel

-- The shorter, noncanonical bit string `10` also decodes to five.
example : verify (delimit [true, false] ++ bitEncode (edges, (1 : ℕ)),
    bitEncode ((0, [(0, 0)], table) : Cert)) = true := by decide +kernel

-- A reversed duplicate edge must fail even though it does not change the simple graph.
example : verify (bitEncode ((5, (1, 0) :: edges, 1) : ℕ × Pairs × ℕ),
    bitEncode ((0, [(0, 0)], table) : Cert)) = false := by decide +kernel

example (w : List Bool) : verify ([true], w) = false := rfl
example (x : List Bool) : verify (x, [true]) = false := by
  have h : bitDecode (α := Cert) [true] = none := rfl
  simp [verify, h]

example : connectedDominatingSetFourRegularDec ∈ Cslib.Complexity.NP :=
  connectedDominatingSetFourRegular_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetFourRegular
