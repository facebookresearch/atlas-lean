/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Spelling

/-!
# Tests for short spellings
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.Spelling

variable {X : Type} [Group X]

-- A zero-code block by itself reduces to one letter for every nonidentity element.
example (A : Subgroup X) (x : X) (hx : x ∈ A) (hn : x ≠ 1) :
    ∃ a : X × ℤ, value [a] = x ∧ a.2 = 0 := by
  let S := fun y : X ↦ fun p : ℤ ↦ y ∈ A ∧ p = 0
  have hr : Rules S Compatible := by
    constructor
    · exact fun y _ h ↦ ⟨0, A.inv_mem h.1, rfl⟩
    · exact fun _ _ _ _ h k _ ↦ Or.inr ⟨0, A.mul_mem h.1 k.1, rfl⟩
  obtain ⟨a, l, hl, he⟩ := reduced hr (Subgroup.subset_closure ⟨0, hx, rfl⟩ :
    x ∈ generated S) hn
  have ha := (hl.1 a List.mem_cons_self).2
  cases l with
  | nil => exact ⟨a, he, ha⟩
  | cons b t =>
    have hb := (hl.1 b (by simp)).2
    exact ((List.isChain_cons_cons.mp hl.2).1 (by rw [ha, hb]; decide)).elim

example {L : X → ℤ → Prop} {a b : X × ℤ} (h : Reduced L Compatible [a, b]) :
    a.2 ≠ -b.2 := by
  have hn : a.2 + b.2 ≠ 0 := (List.isChain_cons_cons.mp h.2).1
  omega

end MathlibExt.GroupTheory.CentralizerBlocks.Spelling
