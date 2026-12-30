/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Arithmetic

namespace MathlibExt.Geometry.SteinerRatio

example : ceilingNorm (-1, 1) = 2 := by decide +kernel

example : barrierBound (4, 0) true = 500 := by decide +kernel

example : excess (arms 1 1 0 0 0 0) ⟨[.a, .b], [(.A, .B)], [], []⟩ = -88 := by
  decide +kernel

example : divisible [arms 1 2 0 0 0 0, arms 2 2 0 0 0 0] 0 1 = false := by
  decide +kernel

end MathlibExt.Geometry.SteinerRatio
