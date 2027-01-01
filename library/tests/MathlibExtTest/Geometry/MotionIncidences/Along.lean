/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.Along

/-! # A coordinate nonzero at the base point along an affine line -/

namespace MathlibExt.Geometry.MotionIncidences

example (u v : Fin 4 → ℝ) (h : u 0 ≠ 0) :
    ∃ R : Finset ℝ, R.card ≤ 1 ∧ ∀ t : ℝ, u 0 + t * v 0 = 0 → t ∈ R := by
  obtain ⟨R, hr, he⟩ := affine_roots (MvPolynomial.isHomogeneous_X ℝ 0) u v
    (fun hz => h (by simpa using hz 0))
  exact ⟨R, hr, fun t ht => he t (by rw [MvPolynomial.eval_X]; exact ht)⟩

end MathlibExt.Geometry.MotionIncidences
