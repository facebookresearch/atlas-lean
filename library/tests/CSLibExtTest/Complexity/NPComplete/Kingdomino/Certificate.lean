/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Certificate

open MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction.Local

/-- The local descent check fails for these two separated cells of color three. -/
example : linked [((4, 2), 3), ((6, 2), 3)] = false := by decide

/-- Adding the connecting square suffices, even if listed last. -/
example : linked [((4, 2), 3), ((6, 2), 3), ((5, 2), 3)] = true := by decide

/-- The proposed placement reuses `(4, 1)` and fails the local legality check. -/
example : legal [((4, 1), 0)] [(((4, 1), 0), ((4, 2), 1))] = false := by decide
