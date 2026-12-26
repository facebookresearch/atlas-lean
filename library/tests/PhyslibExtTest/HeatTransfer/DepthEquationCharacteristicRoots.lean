/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.HeatTransfer.DepthEquationCharacteristicRoots

open HeatConduction

namespace PhyslibExtTest.HeatTransfer.DepthEquationCharacteristicRoots

-- With unit thermal diffusivity and scale, both signs occur and there is no third root.
example (r : ℂ) : r ^ 2 - Complex.I * 2 = 0 ↔
    r = -(1 + Complex.I) ∨ r = 1 + Complex.I := by
  simpa using (depth_equation_characteristic_roots (k := 1) (ω := 2) (β := 1)
    one_pos zero_lt_two one_pos (by simp)).2 r

-- The two branches stay distinct at every positive scale.
example {β : ℝ} (hβ : 0 < β) :
    (1 + Complex.I) * (β : ℂ) ≠ -((1 + Complex.I) * (β : ℂ)) := by
  exact (depth_equation_characteristic_roots (k := 1) (ω := 2 * β ^ 2) one_pos
    (mul_pos zero_lt_two (pow_pos hβ 2)) hβ (by simp)).1

end PhyslibExtTest.HeatTransfer.DepthEquationCharacteristicRoots
