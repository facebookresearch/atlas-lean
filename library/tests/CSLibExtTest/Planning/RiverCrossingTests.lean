/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.RiverCrossing

/-!
# Tests for missionaries and cannibals

The examples check that $5$ pairs cross with a boat of $3$ in $11$ crossings, that $4$ pairs cannot
cross with a boat of $2$, that $1$ pair crosses with a boat of $2$ in $1$ crossing, and that $10$
pairs cross with a boat of $4$ in $17$ crossings. No example assumes a hypothesis.
-/

namespace Cslib.Planning.RiverCrossing

/-- With $5$ pairs and a boat of $3$ seats, some sequence of $11$ crossings brings everyone
across. -/
example : (crossing 5 3).MTr (5, 5, false)
    [(0, 2), (0, 1), (0, 3), (0, 1), (3, 0), (1, 1), (3, 0), (0, 1), (0, 2), (0, 1), (0, 3)]
    (0, 0, true) := by
  refine LTS.MTr.stepL (s2 := (5, 3, true)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (5, 4, false)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (5, 1, true)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (5, 2, false)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (2, 2, true)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (3, 3, false)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (0, 3, true)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (0, 4, false)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (0, 2, true)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (0, 3, false)) (show Move 5 3 _ _ _ by decide) ?_
  refine LTS.MTr.stepL (s2 := (0, 0, true)) (show Move 5 3 _ _ _ by decide) ?_
  exact LTS.MTr.refl

/-- With $4$ pairs and a boat of $2$ seats, no sequence of crossings brings everyone across. -/
example : ¬ (crossing 4 2).CanReach (4, 4, false) (0, 0, true) :=
  no_plan_boat2 le_rfl

/-- With $1$ pair and a boat of $2$ seats, one crossing brings everyone across. -/
example : (crossing 1 2).MTr (1, 1, false) [(1, 1)] (0, 0, true) :=
  LTS.MTr.single _ (show Move 1 2 _ _ _ by decide)

/-- With $10$ pairs and a boat of $4$ seats, some sequence of $17$ crossings brings everyone
across. -/
example : ∃ μs : List (ℕ × ℕ), μs.length = 17 ∧
    (crossing 10 4).MTr (10, 10, false) μs (0, 0, true) :=
  plan_boat4 (N := 10) (by decide)

end Cslib.Planning.RiverCrossing
