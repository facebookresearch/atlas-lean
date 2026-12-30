/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Weighted sums along an injection

If `D : α → β` is injective between finite types, `sourceWeight a ≤ C · targetWeight (D a)` for all
`a`, and `C · targetWeight b ≥ 0` for every `b` outside the range of `D`, then
`∑ sourceWeight ≤ C · ∑ targetWeight`. The constant `C` may be negative. The case `C ≥ 0` and
`targetWeight ≥ 0` is a special case. This is a specialization of `Finset.sum_le_sum_of_injOn`.

## Main results

* `StatMech.Fintype.sum_le_mul_sum_of_injective`.
-/

@[expose] public section

open Finset Set

namespace StatMech

/-- If `D` is injective, `sourceWeight a ≤ C · targetWeight (D a)` for all `a`, and
`C · targetWeight b ≥ 0` for every `b` outside the range of `D`, then
`∑ a, sourceWeight a ≤ C · ∑ b, targetWeight b`. The constant `C` may be negative; the case
`C ≥ 0` and `targetWeight ≥ 0` is a special case. A specialization of
`Finset.sum_le_sum_of_injOn`. -/
theorem Fintype.sum_le_mul_sum_of_injective
    {α β : Type*} [Fintype α] [Fintype β]
    (D : α → β) (hinj : Function.Injective D)
    (sourceWeight : α → ℝ) (targetWeight : β → ℝ)
    (C : ℝ)
    (htarget : ∀ b, b ∉ Set.range D → 0 ≤ C * targetWeight b)
    (hpoint : ∀ a, sourceWeight a ≤ C * targetWeight (D a)) :
    (∑ a, sourceWeight a) ≤ C * ∑ b, targetWeight b := by
  classical
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum_of_injOn D hinj.injOn (Finset.subset_univ _) (fun a _ => hpoint a)
    (fun b _ hb => htarget b (by rintro ⟨a, rfl⟩; exact hb (by simp)))

end StatMech
