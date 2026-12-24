/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Compiler

/-!
# Input guard tests
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- Duplicates within a row and labels at the universe bound are malformed. -/
example : valid (2, [[0, 0]]) = false ∧ valid (2, [[2]]) = false := by decide

/-- A repeated row and an empty set are legal, independently of feasibility. -/
example : valid (1, [[0], [0], []]) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
