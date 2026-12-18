/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.HeatTransfer.RadialConductionResistance

open WantedExt.Physics

namespace PhyslibExtTest.HeatTransfer.RadialConductionResistance

-- A sleeve from radius `1` to radius `2`: its resistance is positive.
example (L k : ℝ) (hL : 0 < L) (hk : 0 < k) : 0 < radialConductionResistance 1 2 L k :=
  (radialConductionResistance_spec one_pos one_le_two hL hk).2.1 one_lt_two

-- An absent sleeve has zero resistance.
example (a L k : ℝ) (ha : 0 < a) (hL : 0 < L) (hk : 0 < k) :
    radialConductionResistance a a L k = 0 :=
  (radialConductionResistance_spec ha le_rfl hL hk).2.2

end PhyslibExtTest.HeatTransfer.RadialConductionResistance
