/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.OscillatorAmplitudeDerivative

/-!
# Frequency derivative of the steady amplitude checks

Concrete consumers of `PhyslibExt.Mechanics.OscillatorAmplitudeDerivative`: for any positive
mass, damping, stiffness and force the amplitude has derivative `0` at the driving frequency
`ω = 0`, and for `m = c = k = F₀ = 1` (damping rate `1 / 2`, natural frequency `1`) it has
derivative `-1` at `ω = 1`.
-/

namespace PhyslibExtTest.Mechanics.OscillatorAmplitudeDerivative

open PhyslibExt.Mechanics.OscillatorResponse

-- At `ω = 0` the factor `ω` in the numerator makes the derivative `0`.
example {m c k F₀ : ℝ} (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hF : 0 < F₀) :
    HasFDerivAt (fun Ω => ⨆ t, |particularResponse m c k F₀ Ω t|)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 0) 0 := by
  simpa using hasFDerivAt_amplitude_particularResponse hm hc hk hF 0

-- For `m = c = k = F₀ = 1` at `ω = 1`: `-2 · (2 · (1 / 2) ^ 2) / ((2 · (1 / 2)) ^ 2) ^ (3 / 2) = -1`.
example :
    HasFDerivAt (fun Ω => ⨆ t, |particularResponse 1 1 1 1 Ω t|)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-1)) 1 := by
  have h := hasFDerivAt_amplitude_particularResponse (m := 1) (c := 1) (k := 1) (F₀ := 1)
    one_pos one_pos one_pos one_pos 1
  have hp : atlasDamping 1 1 = 1 / 2 := by norm_num [atlasDamping]
  have hw : atlasNaturalFrequency 1 1 = 1 := by simp [atlasNaturalFrequency]
  rw [hp, hw] at h
  convert h using 2
  norm_num

end PhyslibExtTest.Mechanics.OscillatorAmplitudeDerivative
