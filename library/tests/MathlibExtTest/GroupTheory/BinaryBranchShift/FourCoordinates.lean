/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.FourCoordinates

/-! For a fourth-power identity on four copies of the binary group, test the bottom subgroup.
Every nontrivial invariant subgroup contains a nonidentity fixed point. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example (s : MulAut (Fin 4 → Γ)) (hs : Fourth s) (A : Subgroup (Fin 4 → Γ))
    (ha : ∀ x, s x ∈ A ↔ x ∈ A) (hn : A ≠ ⊥) :
    ∃ x ∈ A, x ≠ 1 ∧ s x = x := by
  have hb : ∀ x, s x ∈ (⊥ : Subgroup (Fin 4 → Γ)) ↔ x ∈ (⊥ : Subgroup (Fin 4 → Γ)) := by
    simp
  obtain ⟨x, hx, he, ht⟩ := relative_fixed hs A ⊥ ha hb (fun h => hn (bot_unique h))
  exact ⟨x, hx, he, (inv_mul_eq_one.mp (Subgroup.mem_bot.mp ht)).symm⟩
