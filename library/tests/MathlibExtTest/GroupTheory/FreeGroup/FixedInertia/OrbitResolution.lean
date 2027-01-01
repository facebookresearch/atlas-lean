/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.OrbitResolution
import Mathlib.Algebra.Field.ZMod

namespace FreeGroup.FixedInertia.Tests

-- Integrate arbitrary increments modulo two on the positive edges of the free group.
example (z : Bool → FreeGroup Bool → ZMod 2) :
    ∃ f : FreeGroup Bool → ZMod 2, ∀ j x, f (FreeGroup.of j * x) = f x + z j x :=
  integrate_edges (ZMod 2) (.ofFreeGroup Bool) (fun _ _ _ e => mul_right_cancel e) z

-- The endpoints of a translated vertex project to the same orbit.
example (x : FreeGroup Bool →₀ ZMod 2) (g : FreeGroup Bool) :
    project (FreeGroup Bool) (ZMod 2) (translate (ZMod 2) g x - x) = 0 := by
  rw [map_sub, project_translate, sub_self]

end FreeGroup.FixedInertia.Tests
