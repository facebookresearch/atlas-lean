/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63CommensurablePowersImpliesAbelianRefuted

/-! # Noncommuting elements with a common power -/

open MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

example : ∃ (G : Type) (_ : Group G) (x y : G) (k l : ℤ),
    IsMulTorsionFree G ∧ x * y ≠ y * x ∧ k ≠ 0 ∧ l ≠ 0 ∧ x ^ k = y ^ l := by
  by_contra h
  apply commensurablePowersImpliesAbelian_refuted
  intro G inst hfree hcommon x y
  by_contra hxy
  have hx : x ≠ 1 := by rintro rfl; simp at hxy
  have hy : y ≠ 1 := by rintro rfl; simp at hxy
  obtain ⟨k, l, hk, hl, he⟩ := hcommon x y hx hy
  exact h ⟨G, inst, x, y, k, l, hfree, hxy, hk, hl, he⟩
