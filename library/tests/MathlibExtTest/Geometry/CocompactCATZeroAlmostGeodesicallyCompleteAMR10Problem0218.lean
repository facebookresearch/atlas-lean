/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.CocompactCATZeroAlmostGeodesicallyCompleteAMR10Problem0218

namespace MathlibExtTest.Geometry.CocompactCATZeroAlmostGeodesicallyCompleteAMR10Problem0218

open MathlibExt.Geometry.CocompactCATZeroAlmostGeodesicallyCompleteAMR10Problem0218Wanted

open MathlibExt.Geometry.CATZeroSpaceShared

/-- A single radius also works when the time on the ray is prescribed to be `dist a b`. -/
example (X : Type) [MetricSpace X] [ProperSpace X] (hc : IsCATZero X) (hn : ¬ CompactSpace X)
    (hco : IsIsometryCocompact X) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ a b : X, ∃ γ : ℝ → X, IsGeodesicRayFrom γ a ∧
      dist (γ (dist a b)) b ≤ S := by
  obtain ⟨R, hR, h⟩ := cocompactCATZeroAlmostGeodesicallyComplete_holds X hc hn hco
  refine ⟨2 * R, by positivity, fun a b ↦ ?_⟩
  obtain ⟨γ, hγ, t, ht, htb⟩ := h a b
  have hat : dist (γ t) a = t := by
    rw [← hγ.1, hγ.2 t 0 ht le_rfl, sub_zero, abs_of_nonneg ht]
  have hΔ : |dist a b - t| ≤ R := by
    rw [abs_le]
    constructor <;> linarith [dist_triangle (γ t) b a, dist_triangle a (γ t) b,
      dist_comm b a, dist_comm a (γ t)]
  refine ⟨γ, hγ, ?_⟩
  linarith [hγ.2 (dist a b) t dist_nonneg ht, dist_triangle (γ (dist a b)) (γ t) b]

end MathlibExtTest.Geometry.CocompactCATZeroAlmostGeodesicallyCompleteAMR10Problem0218
