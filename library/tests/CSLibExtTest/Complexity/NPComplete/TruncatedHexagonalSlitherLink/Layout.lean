/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Layout

/-!
# Tests of the return path
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- The main rectangle reaches the return path only in the first and last rows. -/
example : bar 16 54 4 ∧ ¬bar 16 54 5 ∧ bar 16 54 19 := by unfold bar; decide

/-- The first vertical link on the left joins two turns. -/
example : turn 16 6 4 ∧ turn 16 6 5 := by unfold turn bar; decide

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
