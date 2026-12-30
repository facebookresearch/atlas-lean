/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.GridInterpolation

namespace MathlibExt.Geometry.Steinhaus

example (v u : ℂ) (h : Filter.Frequently (fun z =>
    let x := v + u * grid z
    ¬LinearIndependent rationalGrid
      ![1, x, starRingEnd ℂ x, x * starRingEnd ℂ x]) gridFilter) :
    ¬LinearIndependent rationalGrid ![1, v, starRingEnd ℂ v + starRingEnd ℂ u,
      v * (starRingEnd ℂ v + starRingEnd ℂ u)] := by
  have hi : Complex.I ∈ rationalGrid := by simpa [grid] using grid_mem (0, 1)
  simpa using independent_parameters hi v u h (zero_mem _) (one_mem _)

end MathlibExt.Geometry.Steinhaus
