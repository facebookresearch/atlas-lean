/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Passage

/-! # Tests for the three steps of a passage -/

open Equiv MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

private abbrev follows :=
  Passage.Step (gate (finRotate 3)) (wheels (finRotate 3))

-- Along a connection the center slot moves to the next arm.
example : follows ((2, 2), some false) ((2, 2), none) := by unfold follows Passage.Step; rfl
example : follows ((2, 2), none) ((0, 2), some true) := by unfold follows Passage.Step; rfl

-- From the resulting odd spoke we may pair at the same slot or advance to slot 1.
example : follows ((0, 2), some true) ((0, 2), some false) := Or.inl rfl
example : follows ((0, 2), some true) ((0, 1), some false) := Or.inr rfl
example : ¬ follows ((0, 2), some true) ((0, 3), some false) := by
  unfold follows Passage.Step
  decide
