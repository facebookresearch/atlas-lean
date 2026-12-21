/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.LiftGroupedPerm

/-! Labeled groups can realize a value packing even when all labels have the same value. -/

namespace List.TestsLiftGrouped

example : ∃ bs : List (List ℕ), bs.flatten.Perm [0,1] ∧
    bs.map (List.map fun _ => 4) = [[4],[],[4]] := by
  apply List.lift_grouped_perm; exact List.Perm.refl _

end List.TestsLiftGrouped
