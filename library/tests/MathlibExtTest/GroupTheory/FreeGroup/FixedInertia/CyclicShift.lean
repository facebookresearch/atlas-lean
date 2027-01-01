/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.CyclicShift
import MathlibExt.GroupTheory.FreeGroup.FixedInertia.TwistedFlags

namespace FreeGroup.FixedInertia.Tests

-- The two-coordinate flag complex of an involution has no nonzero boundary
-- supported on fixed edges.
example (A : Twist Bool (FreeGroup Bool) 2) (x : A.Orbits 2 →₀ ZMod 2)
    (hx : ∀ i, A.rotation 1 i ≠ i → A.d 1 x i = 0) : A.d 1 x = 0 :=
  cyclic_descent A.Orbits A.d A.rotation A.rotation_pow A.d_rotation A.d_squared A.d_exact
    A.bounded A.rotation_ne x hx

end FreeGroup.FixedInertia.Tests
