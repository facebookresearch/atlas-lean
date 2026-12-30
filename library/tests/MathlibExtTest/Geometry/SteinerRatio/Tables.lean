/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Tables

namespace MathlibExt.Geometry.SteinerRatio

example : Certified fourPlans (fourRays 1 1) := four_certified 1 1

example : Certified threePlans (threeRays 0) := three_certified 0

example : threePlans.length + fourPlans.length = 65 := by decide +kernel

end MathlibExt.Geometry.SteinerRatio
