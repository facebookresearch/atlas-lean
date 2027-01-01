/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Geometry

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- The outer return passes through a corner of the switch box. -/
example : IsFree (board 1 [[0, 1, 2]]) (0, 36) :=
  gap_free (c := [[0, 1, 2]]) (j := 56) (0, 0) true (by decide)

/-- The endpoints of the horizontal segment are not crossings. -/
example : ¬ Horizontal [[0, 1, 2]] (0, 1) 410 := by
  unfold Horizontal
  decide

/-- Each projected visit lies within the board and misses its obstacles. -/
example {c : List (List ℕ)} {s : Finset (Fin c.length)} (x : Visit c s) :
    IsFree (board s.card c) (project x) := project_free x

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
