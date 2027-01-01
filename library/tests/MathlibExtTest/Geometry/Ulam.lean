/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Ulam

/-!
# Tests for the half-volume cuts of the solid of revolution
-/

namespace MathlibExtTest.Geometry.Ulam

open MathlibExt.Geometry.UlamWanted.Ulam MeasureTheory
open scoped Real

-- The first odd dimension uses the Abel integral. Test the actual line through the two centers.
example : ∃ K : BodyOfRevolution 3, IsStrictlyConvexBody K.body ∧ ¬ IsCentrallySymmetric K.body ∧
    ∀ (ξ : S 3) (H : CuttingHyperplaneAtLevel K.body ξ (volume.real K.body / 2)),
      ∃ a : ℝ, a • ξ.val = H.lineThroughCentersOfMass := by
  obtain ⟨K, hK, hsym, hfloat⟩ := theorem_1 (d := 3) le_rfl
  exact ⟨K, hK, hsym, fun ξ H => Submodule.mem_span_singleton.mp (hfloat ξ H)⟩

-- The first even dimension has an integer kernel power. Check the change of mass directly.
example : ∃ m : Meridian 2, ∀ s : ℝ, 0 ≤ s → volume.real (m.cap s) = volume.real (m.cap 0) := by
  obtain ⟨m⟩ := exists_meridian 2
  refine ⟨m, fun s hs => ?_⟩
  have h := m.cap_difference (by decide) s 0 0 1
  rw [m.change_eq (by decide) _ _ _ hs] at h
  simpa [sub_eq_zero] using h

-- The offset cannot be affine if its amplitude is nonzero.
example {e : ℝ} (he : e ≠ 0) : ¬∃ p q : ℝ, ∀ s : ℝ, 0 ≤ s → intercept e s = p * s + q := by
  rintro ⟨p, q, h⟩
  obtain ⟨h0, h3, h2⟩ := intercept_values e
  rw [h _ le_rfl] at h0
  rw [h _ (by norm_num)] at h3
  have hp : p = 0 := by linarith
  rw [h _ (by positivity), hp, zero_mul, zero_add] at h2
  exact he (by linarith)

end MathlibExtTest.Geometry.Ulam
