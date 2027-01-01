/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.AxisTorusCoordinates
import Mathlib.Tactic

open AxisPowerTorus AlgebraicTopology
open GridComb (axis)

-- A fold of order (3, 1) leaves a vertical class unchanged, including its sign.
example (u : singularHomologyℤ 1 (TopCat.of UnitAddCircle)) :
    let v := ((singularHomologyℤFunctor 1).map (TopCat.ofHom (axis true))) u
    ((singularHomologyℤFunctor 1).map (TopCat.ofHom (axesPower 3 1))) v = v := by
  obtain ⟨c, hc⟩ := axes_coordinates
  apply frameCoordinates.injective
  rw [frame_powers, (hc u).2]; exact Prod.ext (smul_zero _) (one_smul _ _)
