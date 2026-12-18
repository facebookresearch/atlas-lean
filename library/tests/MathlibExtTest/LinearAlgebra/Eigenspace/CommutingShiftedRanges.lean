/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.CommutingShiftedRanges

open Module LinearMap

namespace MathlibExtTest.LinearAlgebra.Eigenspace.CommutingShiftedRanges

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  {S T : End ℂ V}

-- A vector outside the sum cannot be expressed as a sum of the two shifted outputs.
example (h : Commute S T) : ∃ (a b : ℂ) (v : V),
    ∀ x y : V, (S - a • 1) x + (T - b • 1) y ≠ v := by
  obtain ⟨a, b, hab⟩ := h.exists_sup_range_sub_smul_ne_top
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ range (S - a • 1) ⊔ range (T - b • 1) := by
    by_contra! hall
    exact hab (eq_top_iff.mpr fun x _ ↦ hall x)
  refine ⟨a, b, v, fun x y he ↦ hv ?_⟩
  rw [← he]
  exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩

end MathlibExtTest.LinearAlgebra.Eigenspace.CommutingShiftedRanges
