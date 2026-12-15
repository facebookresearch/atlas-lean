/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.OutwardFirstBoundaryOrientation

/-!
# Tests for the outward-first boundary orientation

The empty basis must distinguish both possible orientations of a point.
-/

open MathlibExt.Geometry.OutwardFirstBoundaryOrientationWanted

example {V : Type*} [AddCommGroup V] [Module ℝ V] (w : Module.Basis (Fin 0) ℝ V) :
    basisSign w w.orientation = 1 ∧ basisSign w (-w.orientation) = -1 := by
  classical
  exact ⟨ite_eq_left rfl, ite_eq_right (Module.Ray.ne_neg_self w.orientation)⟩

#check outward_first_boundary_orientation
