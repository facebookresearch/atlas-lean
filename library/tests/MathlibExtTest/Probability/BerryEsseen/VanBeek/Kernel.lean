/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Kernel

/-!
The midpoint makes the cotangent term vanish. Check both the
functional formula and the modulus of the self-paired coefficient.
-/

namespace BerryEsseen.VanBeek

open Real

example : kernel (1 / 2) ^ 2 = 1 / 4 + (π / 4) ^ 2 := by
  rw [kernel_sq, cot_eq_cos_div_sin, ← div_eq_mul_one_div, cos_pi_div_two]
  ring

example : 2 * π * ‖coeff 2 1‖ = kernel (1 / 2) := by
  simpa using coeff_modulus (by decide : 0 < 1) (by decide : 1 < 2)

example : 1 - (π / 2) ^ 2 / 2 ≤ π / 2 * cot (π / 2) :=
  (cot_bounds (by positivity) le_rfl).2.1

end BerryEsseen.VanBeek
