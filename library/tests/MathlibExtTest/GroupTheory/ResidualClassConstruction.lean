/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ResidualClassConstruction

/-! # Testing the distinction between free subgroups and generating pairs -/

open scoped commutatorElement

/-- A pair inside the free subgroup with nontrivial commutator square cannot generate
this group, although some pair does. -/
example (x y : FreeGroup ℕ) (hne : ⁅x, y⁆ ^ 2 ≠ 1) :
    ∃ (G : Type) (_ : Group G), (∃ a b : G, Subgroup.closure {a, b} = ⊤) ∧
      ∃ f : FreeGroup ℕ →* G, f (⁅x, y⁆ ^ 2) ≠ 1 ∧ Subgroup.closure {f x, f y} ≠ ⊤ := by
  obtain ⟨G, hG, hgen, ⟨f, hf⟩, hrel⟩ := KleinHNN.exists_group
  have hfw : f (⁅x, y⁆ ^ 2) ≠ 1 := by simpa using hf.ne hne
  refine ⟨G, hG, hgen, f, hfw, fun h => hfw ?_⟩
  rw [map_pow, map_commutatorElement, hrel _ _ h]
