/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import MathlibExt.Geometry.Manifold.RiemannSurface.SimplePole

/-!
# Tests for compact Riemann surfaces with a function that has one simple pole
-/

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.RiemannSurface.SimplePole

-- The coordinate `z` of the Riemann sphere has one simple pole, at `∞`: near this point it is
-- `1 / w` in the coordinate `w` at `∞`. So the hypotheses of the theorem can be satisfied, and
-- here the biholomorphism is the identity.
example : ∃ Φ : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ, ∀ x, Φ x = x := by
  have : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) (by simp)
  obtain ⟨Φ, h, h'⟩ :=
    RiemannSurface.exists_diffeomorph_onePoint_of_meromorphicOrderAt_eq_neg_one
      (F := RiemannSphere.chartCoe) (p := OnePoint.infty)
      (fun x hx ↦ mdifferentiableAt_atlas (by simp [RiemannSphere.atlas_eq]) (by simpa using hx))
      (by
        have h : RiemannSphere.chartCoe ∘ RiemannSphere.chartInfty.symm = (id : ℂ → ℂ)⁻¹ := by
          ext w
          by_cases hw : w = 0
          · subst hw
            have h0 : RiemannSphere.chartCoe OnePoint.infty = 0 := rfl
            simp [h0]
          · simp [OnePoint.invCoe_of_ne_zero hw]
        rw [RiemannSphere.chartAt_infty, h, RiemannSphere.chartInfty_infty,
          meromorphicOrderAt_inv, meromorphicOrderAt_id])
  refine ⟨Φ, fun x ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty => exact h
  | coe z => rw [h' _ (OnePoint.coe_ne_infty z), RiemannSphere.chartCoe_coe]

end MathlibExtTest.Geometry.Manifold.RiemannSurface.SimplePole
