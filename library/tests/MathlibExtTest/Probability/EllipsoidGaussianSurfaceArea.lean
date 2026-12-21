/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.EllipsoidGaussianSurfaceArea

/-! # Tests for the universal Gaussian surface-area bound -/

open MathlibExt.Probability.EllipsoidGaussianSurfaceAreaAIMConvexGeometryProblem30Wanted

example : ∃ C : ℝ, ∀ (n : ℕ) (T : En n ≃L[ℝ] En n) (c : En n),
    gaussianSurfaceArea {x | ‖T (x - c)‖ ≤ 1} ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := ellipsoidGaussianSurfaceAreaBounded_holds
  exact ⟨C, fun n T c => hC n _ ⟨T, c, rfl⟩⟩

example (A : Set (En 0)) (hA : IsEllipsoid A) : gaussianSurfaceArea A = 0 := by
  obtain ⟨T, c, rfl⟩ := hA
  have hu : {x : En 0 | ‖T (x - c)‖ ≤ 1} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    simp [Subsingleton.elim x c]
  rw [hu]
  simp [gaussianSurfaceArea]
