/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.MinimalSphericalAreaOfUnivalentImage

/-! # Equality and strict inequality for spherical area -/

open Metric

namespace MathlibExt.Analysis.MinimalSphericalAreaUnivalentAMR22Problem6078Wanted

example : sphericalArea (ball 0 1) = 2 * Real.pi := by
  have hi : UnivalentClassSShared.IsNormalizedUnivalent id :=
    ⟨differentiableOn_id, Set.injOn_id _, rfl, deriv_id _⟩
  simpa only [Set.image_id] using
    (minimalSphericalAreaOfUnivalentImage_holds id hi).2.mpr (Set.eqOn_refl _ _)

example {f : ℂ → ℂ} (hf : UnivalentClassSShared.IsNormalizedUnivalent f)
    {z : ℂ} (hz : z ∈ ball 0 1) (hne : f z ≠ z) :
    2 * Real.pi < sphericalArea (f '' ball 0 1) := by
  obtain ⟨h, he⟩ := minimalSphericalAreaOfUnivalentImage_holds f hf
  exact lt_of_le_of_ne h fun e => hne (he.mp e.symm hz)

end MathlibExt.Analysis.MinimalSphericalAreaUnivalentAMR22Problem6078Wanted
