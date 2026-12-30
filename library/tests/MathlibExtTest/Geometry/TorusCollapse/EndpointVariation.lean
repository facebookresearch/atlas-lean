/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.EndpointVariation

/-! # A linear path with its endpoint moving at constant velocity -/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

example : ∃ W, EndpointVariation (fun t : ℝ => 2 * t) (fun s => 2 + s)
    (fun _ => 1) W := by
  apply endpoint_variation <;> first | fun_prop | norm_num

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
