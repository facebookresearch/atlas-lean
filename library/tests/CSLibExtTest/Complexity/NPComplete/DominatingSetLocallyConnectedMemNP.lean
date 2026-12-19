/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetLocallyConnectedMemNP

/-! # Tests for the locally connected DOMINATING SET verifier -/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetLocallyConnectedMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DominatingSet (DominatingSetInstance)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected

example : dominatingSetLocallyConnectedDec ∈ Cslib.Complexity.NP :=
  dominatingSetLocallyConnected_mem_NP

private abbrev triangle : DominatingSetInstance := (3, [(0, 1), (1, 2), (2, 0)], 1)

-- Each neighbourhood is an edge. The smaller endpoint is the root.
private abbrev rows : List Row :=
  [(0, 1, [0, 0, 1]), (1, 0, [0, 0, 1]), (2, 0, [0, 1, 0])]

example : verify (bitEncode triangle, bitEncode ((triangle.2.1, [2], rows) : Cert)) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A flat depth assignment gives no descent from a non-root neighbour.
example : check triangle (triangle.2.1, [2], (0, 1, [0, 0, 0]) :: rows.tail) = false := by
  decide

-- Neither omitting a vertex by repeating another row nor exceeding the budget works.
example : check triangle (triangle.2.1, [2], (1, 0, [0, 0, 1]) :: rows.tail) = false := by
  decide

example : check triangle (triangle.2.1, [0, 1], rows) = false := by decide

example : check triangle (triangle.2.1, [], rows) = false := by decide

-- A path of length two has a dominating centre, but its two neighbours are disconnected.
example : check (3, [(0, 1), (1, 2)], 1) ([(0, 1), (1, 2)], [1],
    [(0, 1, []), (1, 0, [0, 0, 1]), (2, 1, [])]) = false := by decide

-- A truncated certificate fails before the row checks.
example : verify (bitEncode triangle, [true]) = false := by
  have h : bitDecode (α := Cert) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.DominatingSetLocallyConnectedMemNP
