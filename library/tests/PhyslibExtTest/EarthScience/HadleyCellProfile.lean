/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.HadleyCellProfile

/-!
# Hadley-cell potential-temperature profile checks

A non-vacuity check of `EarthScience.hadleyCell_angularMomentum_quartic_profile`: with all
constants equal to `1`, the wind `u φ z = φ² z` and the potential temperature
`θ φ z = -φ⁴ / 2` satisfy every hypothesis, and the theorem returns their quartic profile.
-/

namespace PhyslibExtTest.EarthScience.HadleyCellProfile

-- Unit constants, `u φ z = φ² z` (zero at the surface, `φ²` at the top) and `θ φ z = -φ⁴ / 2`
-- satisfy the hypotheses; the averaged temperature at `φ = 1` is its equatorial value minus `1/2`.
example :
    (1 / 1 * ∫ _ in (0 : ℝ)..1, -((1 : ℝ) ^ 4 / 2)) =
      (1 / 1 * ∫ _ in (0 : ℝ)..1, -((0 : ℝ) ^ 4 / 2)) - 1 * (1 ^ 2 * 1 ^ 2 / (2 * 1 * 1)) * 1 ^ 4 :=
  (EarthScience.hadleyCell_angularMomentum_quartic_profile (Ω := 1) (a := 1) (g := 1) (H := 1)
    (θ₀ := 1) one_pos one_pos one_pos one_pos (u := fun φ z => φ ^ 2 * z)
    (uz := fun φ _ => φ ^ 2) (θ := fun φ _ => -(φ ^ 4 / 2)) (θφ := fun φ _ => -(2 * φ ^ 3))
    (fun φ z _ => by simpa using (hasDerivAt_id z).const_mul (φ ^ 2))
    (fun _ => continuousOn_const) (by fun_prop) (by fun_prop)
    (fun φ _ => by
      have h := ((hasDerivAt_pow 4 φ).div_const 2).neg
      convert h using 1
      ring)
    (fun φ z _ => by ring) (fun φ => by ring) (fun φ => by ring) 1).2

end PhyslibExtTest.EarthScience.HadleyCellProfile
