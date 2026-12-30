/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeSubgroupCover
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for Scorza's three-subgroup criterion

The Klein four-group and its product with a group of order two admit covers, but the cyclic
group of order four does not.
-/

open MathlibExt.GroupTheory.ThreeSubgroupCover

private abbrev Klein := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

example : ∃ A B C : Subgroup Klein,
    A ≠ ⊤ ∧ B ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C :=
  (three_subgroup_cover_iff Klein).mpr ⟨MonoidHom.id _, Function.surjective_id⟩

-- A nontrivial kernel is allowed.
example : ∃ A B C : Subgroup (Klein × Multiplicative (ZMod 2)),
    A ≠ ⊤ ∧ B ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C :=
  (three_subgroup_cover_iff _).mpr ⟨MonoidHom.fst _ _, Prod.fst_surjective⟩

example : ¬ ∃ A B C : Subgroup (Multiplicative (ZMod 4)),
    A ≠ ⊤ ∧ B ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C := by
  intro h
  obtain ⟨f, hf⟩ := (three_subgroup_cover_iff _).mp h
  have hcop := (Group.isCyclic_prod_iff.mp (isCyclic_of_surjective f hf)).2.2
  simp [Nat.card_eq_fintype_card] at hcop
