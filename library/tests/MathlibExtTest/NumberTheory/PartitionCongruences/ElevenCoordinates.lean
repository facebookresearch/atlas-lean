/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.ElevenCoordinates

/-!
# Coordinate vanishing at infinity
-/

open MathlibExt.PartitionCongruences.Eleven UpperHalfPlane PowerSeries Filter
open scoped Topology

example : Tendsto first atImInfty (𝓝 0) ∧ Tendsto second atImInfty (𝓝 0) := by
  obtain ⟨x, y, qx, qy, _, hx, hy⟩ := coordinate_expansions
  have cx : constantCoeff x = 0 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using X_pow_dvd_iff.mp hx 0 (by decide)
  have cy : constantCoeff y = 0 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using X_pow_dvd_iff.mp hy 0 (by decide)
  exact ⟨cx ▸ qx.limit, cy ▸ qy.limit⟩
