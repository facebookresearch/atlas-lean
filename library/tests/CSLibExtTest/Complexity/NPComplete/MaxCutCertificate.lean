/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxCutCertificate

/-!
# Tests for the MAXIMUM CUT cut certificate
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCut.Verification

-- One edge of a path on three vertices, colored `0` and `1`, cuts one edge.
example : cutOk 3 1 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [(0, 1)] [(0, 1)] = true := by decide

-- The selected edges must be edges of the input.
example : cutOk 3 1 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [(0, 2)] [(0, 1)] = false := by decide

-- The number of selected edges must be the bound.
example : cutOk 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [(0, 1)] [(0, 1)] = false := by decide

-- A reversed copy of an edge makes the input malformed.
example : cutOk 2 1 [(0, 1), (1, 0)] [(0, 1), (1, 0)] [(0, 1)] [(0, 1)] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MaxCut.Verification
