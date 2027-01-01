/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeClassesNoReal.AffineSeed

/-!
# Tests for the affine construction
-/

open MathlibExt.GroupTheory.ThreeClassesNoReal

/-- The marked element has infinite order, and its square must fall into one of the two
nonidentity classes. -/
example : ∃ (G : Type) (_ : Group G) (a : G), ¬ IsOfFinOrder a ∧
    (IsConj (a ^ 2) a ∨ IsConj (a ^ 2) a⁻¹) := by
  obtain ⟨G, _, a, hf, hn, hc⟩ := exists_inverse_classes
  have h : ¬ IsOfFinOrder a := fun e ↦ hn (by rw [hf a e]; simp)
  exact ⟨G, inferInstance, a, h, (hc (a ^ 2)).resolve_left fun e ↦
    h (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, e⟩)⟩
