/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.HeatTransfer.SleeveHeatRate

open WantedExt.Physics CorrelationDomains

namespace PhyslibExtTest.HeatTransfer.SleeveHeatRate

-- A bare cylinder below ambient absorbs heat. No Fourier state is required.
example {a L k h Ti Tinf Q : ℝ} (ha : 0 < a) (hL : 0 < L) (hk : 0 < k) (hh : 0 < h)
    (hcold : Ti < Tinf)
    (hfilm : Q = (convectiveHeatRate ⟨h⟩ ⟨2 * Real.pi * a * L⟩ ⟨Ti - Tinf⟩).val) :
    Q < 0 := by
  rw [sleeveHeatRate (T := fun _ => Ti) (Tinf := Tinf) ha le_rfl hL hk hh rfl
    (fun hlt => (lt_irrefl a hlt).elim) hfilm,
    (radialConductionResistance_spec ha le_rfl hL hk).2.2, zero_add]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hcold) (by positivity)

-- For positive thickness, equality of the inner and ambient temperatures forces zero rate.
example {a b L k h t Q : ℝ} {T : ℝ → ℝ} (ha : 0 < a) (hab : a < b) (hL : 0 < L)
    (hk : 0 < k) (hh : 0 < h) (hi : T a = t)
    (hs : (steadyRadialFourierState a b L k ha hab hL hk).val T Q)
    (hf : Q = (convectiveHeatRate ⟨h⟩ ⟨2 * Real.pi * b * L⟩ ⟨T b - t⟩).val) :
    Q = 0 := by
  rw [sleeveHeatRate (Tinf := t) ha hab.le hL hk hh hi (fun _ => hs) hf, sub_self, zero_div]

end PhyslibExtTest.HeatTransfer.SleeveHeatRate
