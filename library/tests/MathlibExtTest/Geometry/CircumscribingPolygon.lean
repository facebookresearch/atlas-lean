/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.CircumscribingPolygon

open MathlibExt.Geometry.CircumscribingPolygonAMR131Problem0014Wanted
open MathlibExt.Geometry.SegmentVisibilityShared

-- In the given order every input segment is already an edge, including the last pair.
example {m : ℕ} (e : Fin (2 * m) → ℝ × ℝ) {K : Set (ℝ × ℝ)} (h : IsRegion e K) :
    IsCircumscribing e (Equiv.refl _) := by
  refine ⟨K, h, fun k ↦ Or.inl ⟨⟨2 * k.val, two_mul_val_lt k⟩, ?_⟩⟩
  have hrot : finRotate (2 * m) ⟨2 * k.val, two_mul_val_lt k⟩ =
      ⟨2 * k.val + 1, two_mul_val_add_one_lt k⟩ := by
    cases m with
    | zero => exact k.elim0
    | succ m => exact finRotate_of_lt (n := 2 * m + 1) (by omega)
  rw [hrot]
  rfl

-- The negation supplies a family with no qualifying cycle, not just a failing ordering.
example : ∃ (m : ℕ) (e : Fin (2 * m) → ℝ × ℝ), IsDisjointSegmentFamily e ∧
    ¬ Collinear ℝ (Set.range e) ∧ ∀ π : Equiv.Perm (Fin (2 * m)),
      (∀ t, SegAdj e (π t) (π (finRotate (2 * m) t))) →
      IsSimplePolygon (e ∘ π) → ¬ IsCircumscribing e π := by
  by_contra! h
  apply circumscribingPolygonExists_refuted
  intro m e hd hn
  exact h m e hd hn
