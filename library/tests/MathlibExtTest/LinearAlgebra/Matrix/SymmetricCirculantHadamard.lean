/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SymmetricCirculantHadamard

/-! # Tests for the symmetric circulant Hadamard obstruction -/

open Matrix

-- Order 36 passes the square-order and odd-square-root restrictions: symmetry still fails.
example (v : ZMod 36 → ℝ) (hv : (circulant v).IsHadamard) : ¬(circulant v).IsSymm := by
  intro hs
  have h := exists_symmetric_circulant_isHadamard_iff.mp ⟨v, hs, hv⟩
  omega

-- A circulant of order two is automatically symmetric, so here no extra symmetry
-- assumption is needed.
example (v : ZMod 2 → ℝ) : ¬ (circulant v).IsHadamard := by
  intro hv
  have hs : (circulant v).IsSymm := circulant_isSymm_iff.mpr fun i ↦ by
    rw [show -i = i from ZModModule.neg_eq_self i]
  have h := exists_symmetric_circulant_isHadamard_iff.mp ⟨v, hs, hv⟩
  omega

-- Both exceptional orders occur, not just the upper bound n ≤ 4.
example : (∃ v : ZMod 1 → ℝ, (circulant v).IsSymm ∧ (circulant v).IsHadamard) ∧
    ∃ v : ZMod 4 → ℝ, (circulant v).IsSymm ∧ (circulant v).IsHadamard :=
  ⟨exists_symmetric_circulant_isHadamard_iff.mpr (Or.inl rfl),
    exists_symmetric_circulant_isHadamard_iff.mpr (Or.inr rfl)⟩
