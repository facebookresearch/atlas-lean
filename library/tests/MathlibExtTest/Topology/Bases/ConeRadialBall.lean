/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Bases.ConeRadialBall
import Mathlib.Tactic

noncomputable section
open Set Filter Topology ConeApex

-- The base of the cone remains the actual norm-one vectors.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (v : Metric.sphere (0 : E) 1) : (radial (mark v 0)).val = v.val := by rw [radial_mark]; simp

end
