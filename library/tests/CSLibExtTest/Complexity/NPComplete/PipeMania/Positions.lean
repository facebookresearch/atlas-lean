/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Positions

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- The outer gap of a selected switch returns to the output paired with slot three. -/
example : gapPoint [[0, 1, 2]] (0, 0) true 76 = (16, 32) := by decide

/-- The cut jumps directly from the terminal leg to the source without a horizontal wire. -/
example : wirePoint [[0, 1, 2]] (0, 0) 1025 = (1041, 8) ∧
    wirePoint [[0, 1, 2]] (0, 0) 1026 = (1041, 4) := by decide

/-- An ordinary wire descends to its input after both legs and the horizontal traverse. -/
example : wirePoint [[0, 1, 2]] (0, 1) 824 = (16, 12) := by decide

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
