/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Frames

/-! Test recovery of the relative frame when both eigenbases agree. -/

open MetaMathlibExt.SpecialLinearGrowth Matrix
open scoped MatrixGroups

example {E I : Type*} [Field E] [Fintype I] [DecidableEq I] {g S x : GL I E}
    (h : Regular (g * S) x) : InTorus S (g⁻¹ * g) := by
  obtain ⟨_, e, i⟩ := h
  exact e.same_order e i
