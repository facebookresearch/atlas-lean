/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Runs

/-! # Tests for straight runs and their junctions -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

-- The heavy endpoint skips two positions. Count the turn once.
private def spoke : List Run :=
  [⟨(0, 0), (0, 0), 5⟩, ⟨(3, 0), (6, 0), 1⟩, ⟨(6, 1), (6, 3), 1⟩]

example : Wire (spoke.flatMap Run.points) := Run.wire_of_check (by decide)
example : (spoke.flatMap Run.points).length = 8 := by decide
example : Run.check [⟨(0, 0), (0, 0), 5⟩, ⟨(2, 0), (4, 0), 1⟩] = false := by decide

-- Parallel runs touch at their intended junction and again one step back.
example : Run.link ⟨(0, 0), (4, 0), 1⟩ ⟨(4, 1), (0, 1), 1⟩ = false := by decide

-- All successive junctions pass, but the last point also touches the first.
example : Run.check [⟨(0, 0), (2, 0), 1⟩, ⟨(2, 1), (2, 2), 1⟩,
    ⟨(1, 2), (0, 2), 1⟩, ⟨(0, 1), (0, 1), 1⟩] = false := by decide

example : Run.check [⟨(1, 1), (-1, -1), 1⟩] = false := by decide
example : Run.check [⟨(1, 1), (-1, 1), 5⟩] = false := by decide
