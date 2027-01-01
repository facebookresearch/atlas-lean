/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.TreeProduct
import Mathlib.Algebra.Field.ZMod

namespace FreeGroup.FixedInertia.Tests

-- A simultaneous positive step has no intermediate corner moving twice in one coordinate.
example (x y z : Bool → FreeGroup Bool)
    (h : boxStep (.ofFreeGroup Bool) x y) (k : boxStep (.ofFreeGroup Bool) y z)
    (l : boxStep (.ofFreeGroup Bool) x z) (hy : x true ≠ y true) : y true = z true :=
  (step_triangle _ (h true) (k true) (l true)).resolve_left hy

-- Every one-cycle in a square grid over the two-element field bounds.
example (z : Flag.Chains (ZMod 2)
    (boxStep (.ofFreeGroup Unit) (I := Bool)) 2)
    (h : Flag.boundary _ _ 1 z = 0) : ∃ y, Flag.boundary (ZMod 2) _ 2 y = z :=
  box_exact _ _ 0 _ h

end FreeGroup.FixedInertia.Tests
