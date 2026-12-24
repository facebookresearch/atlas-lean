/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Bases.ConeBallDimension
import Mathlib.Tactic

noncomputable section
open Set Filter Topology ConeApex

-- In an arbitrary dimension the inverse coordinates are continuous along the unit sphere.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (v : Metric.sphere (0 : E) 1) : ContinuousAt (polar (E := E)) (radial (mark v 0)) := by
  apply (polar_continuousAt _).mpr; left
  rw [radial_mark]; simpa using Metric.ne_of_mem_sphere v.property one_ne_zero

end
