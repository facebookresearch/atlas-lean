/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Trace

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- A selected gap may be longer than any unselected gap. Its switch is shorter in total. -/
example : gapLength 0 true = 76 ∧ gapLength 2 true = 4 ∧ gapLength 0 false = 28 := by decide

/-- For one selected triple the single extra visit is the source. -/
example : Fintype.card (Visit [[0, 1, 2]] {0}) = target (board 1 [[0, 1, 2]]) + 1 :=
  card_visit (by decide) (by decide)

/-- The successor changes blocks at the end of the four-step gap. -/
example : (advance (c := [[0, 1, 2]]) (s := {0}) ⟨((0, 1), true), ⟨3, by decide⟩⟩).1 =
    ((0, 0), false) := by decide

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
