/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumHallRayNLagrangeSpectrum
import MathlibExt.NumberTheory.NLagrangeSqrtTwo

namespace MathlibExtTest.NumberTheory.NLagrangeSpectrumHallRayNLagrangeSpectrum

open MetaMathlibExt

example : (2 * sInf {c : ℝ | Set.Ici c ⊆ nLagrangeSpectrum 1} + 1) ∈
    nLagrangeSpectrum 2 := by
  apply (hall_ray_nLagrangeSpectrum 2 (by decide)).1
  change (2 : ℝ) * _ ≤ 2 * _ + 1
  linarith

example : 3 * sInf {c : ℝ | Set.Ici c ⊆ nLagrangeSpectrum 1} ∈ nMarkoffSpectrum 3 := by
  obtain ⟨hRay, hSubset⟩ := hall_ray_nLagrangeSpectrum 3 (by decide)
  exact hSubset (hRay le_rfl)

example : Real.sqrt 8 ∈ nMarkoffSpectrum 1 := by
  apply (hall_ray_nLagrangeSpectrum 1 le_rfl).2
  exact ⟨Real.sqrt 2, irrational_sqrt_two, lagrange_value_sqrt_two⟩

end MathlibExtTest.NumberTheory.NLagrangeSpectrumHallRayNLagrangeSpectrum
