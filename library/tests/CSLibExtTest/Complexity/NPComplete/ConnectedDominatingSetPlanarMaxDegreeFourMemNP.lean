/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourMemNP

/-! # Tests for the planar connected domination verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour

open MetaMathlibExt.BitstringEncoding

/-- The test of the first part of a certificate on the path `0 - 1 - 2` (prefixed by `pre`) with
bound `k`. -/
private def check (pre : List (ℕ × ℕ)) (k : ℕ) (c : Cert) : Bool :=
  setTest ((3, pre ++ [(0, 1), (1, 2)], k), c)

-- The middle vertex dominates the path.
example : check [] 1 ([(1, 1, 0)], [1, 1, 1]) = true := by decide +kernel
-- A larger bound also accepts, and two members may form a tree.
example : check [] 2 ([(1, 1, 0), (0, 1, 1)], [0, 1, 1]) = true := by decide +kernel
-- The bound is respected.
example : check [] 0 ([(1, 1, 0)], [1, 1, 1]) = false := by decide +kernel
example : check [] 1 ([(1, 1, 0), (0, 1, 1)], [0, 1, 1]) = false := by decide +kernel
-- Two members of depth `0` are rejected, even though each dominates part of the path.
example : check [] 2 ([(0, 0, 0), (2, 2, 0)], [0, 0, 2]) = false := by decide +kernel
-- A parent must be joined to its child and have smaller depth.
example : check [] 2 ([(1, 1, 0), (0, 2, 1)], [0, 1, 1]) = false := by decide +kernel
example : check [] 2 ([(1, 1, 0), (0, 1, 0)], [0, 1, 1]) = false := by decide +kernel
-- Every vertex needs a dominator in the set, and the list of dominators covers all vertices.
example : check [] 1 ([(1, 1, 0)], [1, 1, 0]) = false := by decide +kernel
example : check [] 1 ([(1, 1, 0)], [1, 1]) = false := by decide +kernel
-- A reversed duplicate edge makes the instance malformed.
example : check [(1, 0)] 1 ([(1, 1, 0)], [1, 1, 1]) = false := by decide +kernel

-- The verifier rejects as soon as the first part of the certificate fails.
example : verify (bitEncode ((3, [(0, 1), (1, 2)], 0) :
    ConnectedDominatingSet.ConnectedDominatingSetInstance),
    delimit (bitEncode (([(1, 1, 0)], [1, 1, 1]) : Cert)) ++ bitEncode ([] : Drawing)) = false := by
  decide +kernel
example (w : List Bool) : verify ([true], w) = false := rfl

example : connectedDominatingSetPlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP :=
  connectedDominatingSetPlanarMaxDegreeFour_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour
