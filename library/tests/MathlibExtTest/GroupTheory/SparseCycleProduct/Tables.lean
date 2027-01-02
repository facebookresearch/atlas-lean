/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SparseCycleProduct.Tables

namespace MathlibExt.GroupTheory.SparseCycleProduct

example : Tile 13 (.loose 13) .grow .grow := by
  obtain ⟨m, h, h', t⟩ := loose (s := 13) (by decide) le_rfl
  rwa [le_antisymm h' h] at t

example : ∃ m, Tile m (.turn 1) (.turn 2) (.turn 2) := by
  obtain ⟨m, _, _, t⟩ := switchThree (a := 1) (g := 1) (h := 0)
    le_rfl (by decide) (by decide) (by decide)
  exact ⟨m, t⟩

example : ∃ m, 10 ≤ m ∧ m ≤ 11 ∧ Tile m (.turn 2) (.turn 5) (.turn 8) :=
  switchThree (a := 2) (g := 3) (h := 3) (by decide) le_rfl le_rfl le_rfl

end MathlibExt.GroupTheory.SparseCycleProduct
