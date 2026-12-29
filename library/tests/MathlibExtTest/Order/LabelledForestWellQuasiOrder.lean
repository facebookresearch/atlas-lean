/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.LabelledForestWellQuasiOrder

namespace MathlibExtTest.Order.LabelledForestWellQuasiOrder

open Relation Set

-- The natural numbers, as an infinite path in which `c` is the child of `c + 1`.
example : ({n : ℕ | 0 < n} ∪ {0}).PartiallyWellOrderedOn (· ≤ ·) := by
  refine PartiallyWellOrderedOn.of_labelled_forest (child := fun c e ↦ e = c + 1) (rk := id)
    (φ := fun _ ↦ 0) (by simp) 1 0 (partiallyWellOrderedOn_singleton 0) ?_ (by simp) ?_ ?_
  · intro e _ c _
    rcases Nat.eq_zero_or_pos c with h | h
    exacts [.inr h, .inl h]
  · rintro e - f - h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (h.1 ▸ Nat.le_succ _)
  · intro s hs hC
    have hpred : ∀ i, s i = s i - 1 + 1 := fun i ↦ (Nat.sub_add_cancel (hs i)).symm
    obtain ⟨i, j, hij, h⟩ := hC.exists_lt (f := fun i ↦ s i - 1) fun i ↦ ⟨i, hpred i⟩
    exact ⟨i, j, hij, by rw [hpred i, hpred j]; exact Nat.succ_le_succ h⟩

end MathlibExtTest.Order.LabelledForestWellQuasiOrder
