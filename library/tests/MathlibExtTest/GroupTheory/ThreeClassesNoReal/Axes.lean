/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeClassesNoReal.Axes

/-!
# Tests for actions on discrete trees
-/

open MathlibExt.GroupTheory.ThreeClassesNoReal

variable {G V : Type} [Group G] [MulAction G V] [Nonempty V] {T : TreeMetric V}

/-- An involution must fix a vertex, without any bound on stabilizers. -/
example (a : T.Action G) {g : G} (h : g ^ 2 = 1) : ∃ x : V, g • x = x :=
  a.fixed_of_finite (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, h⟩)

/-- Every element centralizing a translation belongs to the same cyclic subgroup. -/
example (a : T.Action G) (hf : ∀ g : G, IsOfFinOrder g → g = 1)
    (hb : ∀ (g : G) (x y : V), g • x = x → g • y = y → 3 ≤ T.d x y → g = 1)
    {g s : G} (hg : ∀ x : V, g • x ≠ x) (h : Commute s g) :
    ∃ C : Subgroup G, IsCyclic C ∧ g ∈ C ∧ s ∈ C := by
  obtain ⟨C, hc, hm, hmem⟩ := a.exists_malnormal hf hb hg
  have hne : g ≠ 1 := by rintro rfl; exact hg (Classical.arbitrary V) (one_smul _ _)
  exact ⟨C, hc, hmem, hm hmem hne s (by rwa [h.eq, mul_inv_cancel_right])⟩
