/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SparseCycleProduct.Transport

namespace MathlibExt.GroupTheory.SparseCycleProduct

example : Realized 9 (9, 0) (9, 0) (9, 0) := initial.fill (m := 4) rfl

example : Realized 18 (18, 0) (18, 0) (5, {13}) := by
  obtain ⟨m, hl, hu, t⟩ := loose (s := 13) (by decide) le_rfl
  rw [le_antisymm hu hl] at t
  exact (initial.extend t).reverse

example : ∃ n X, Realized n (X, 0) (X, 0) (2, {6}) ∨
    Realized n (X, 0) (X, 0) (3, {6}) := by
  obtain ⟨m, hl, hu, t⟩ := switchOne (a := 1) le_rfl (by decide)
  rcases show m = 3 ∨ m = 4 by omega with rfl | rfl
  · exact ⟨8, 8, .inl (initial.extend t).rotate⟩
  · exact ⟨9, 9, .inr (initial.extend t).rotate⟩

end MathlibExt.GroupTheory.SparseCycleProduct
