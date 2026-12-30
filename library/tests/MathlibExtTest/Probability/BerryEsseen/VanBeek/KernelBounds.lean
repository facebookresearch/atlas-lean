/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.KernelBounds

/-!
Both estimates apply at the shared midpoint. At three quarters
the endpoint estimate bounds the kernel by one.
-/

namespace BerryEsseen.VanBeek

example : kernel (1 / 2) ≤ 105 / 100 ∧
    kernel (1 / 2) ≤ 3142 / 1000 * (1 / 2) * (1 - 1 / 2) * (1 + 5 / 4 * (1 - 1 / 2) ^ 2) :=
  ⟨kernel_first (by norm_num) le_rfl, kernel_second le_rfl (by norm_num)⟩

example : kernel (3 / 4) ≤ 1 := by
  convert kernel_last le_rfl (by norm_num) using 1
  norm_num

end BerryEsseen.VanBeek
