/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.PointLineDuality
import MathlibExt.Geometry.SharpIncidenceGrid

namespace Cslib.Algorithms.Lean.Geometry.SharpIncidenceGridTest

open MathlibExt.Geometry.SharpIncidenceGrid
open MathlibExt.Geometry.SzemerediTrotter.IncidenceAlgebra (Plane planeCoordinates)

-- The two representations of the line agree after taking coordinates.
private theorem graph_preimage (a b : ℝ) :
    ((slopeInterceptLine a b).val : Set Plane) =
      planeCoordinates ⁻¹' ((NonverticalLine.graph a b).val.val : Set (ℝ × ℝ)) := by
  ext p
  change p ∈ (slopeInterceptLine a b).val ↔
    planeCoordinates p ∈ (NonverticalLine.graph a b).val.val
  rw [mem_slopeInterceptLine, NonverticalLine.mem_graph]
  rfl

end Cslib.Algorithms.Lean.Geometry.SharpIncidenceGridTest
