/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Geometry

/-!
# Interior flags of the two orientations
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- A vertical edge joins consecutive rows, joining a down-pointing flag to an up-pointing one. -/
example (i : TruncatedHexagonalSlitherLinkInstance) (hx : 3 ≤ width i) (hy : 3 ≤ height i) :
    (Graph i).Adj (pole 3 1) (pole 3 2) :=
  (full_of_inside (i := i) (x := 3) (y := 1) (by unfold Inside; omega)).v

/-- A horizontal detour contributes two sides to its triangle. -/
example (E : List (Sym2 Point)) (h : Across E 3 1 1) :
    (triangleSides (3, 1)).countP (· ∈ E) = 2 := h.count

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
