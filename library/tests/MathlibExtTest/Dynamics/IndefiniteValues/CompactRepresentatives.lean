/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.CompactRepresentatives

/-! # Separation of an integral shear -/

namespace MathlibExt.Dynamics.IndefiniteValues

example : ∃ C : Set M3, IsCompact C ∧ ∀ r s : ℤ, ∃ γ : M3, Change γ ∧
    liftPlane 1 0 0 1 r s * γ ∈ C := by
  have h : Separated 1 1 := by
    intro z hz
    rw [Matrix.one_mulVec]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    apply le_trans _ (norm_le_pi_norm (realCol z) i)
    rw [Real.norm_eq_abs]
    change (1 : ℝ) ≤ |(z i : ℝ)|
    exact_mod_cast Int.one_le_abs hi
  obtain ⟨C, hC, hr⟩ := compact_representatives zero_lt_one 1
  refine ⟨C, hC, fun r s => ?_⟩
  have hf := change_liftPlane (i := 1) (j := 0) (k := 0) (l := 1) (by decide) r s
  exact hr _ (by rw [hf.det, abs_one]) (by simpa using h.change hf)

end MathlibExt.Dynamics.IndefiniteValues
