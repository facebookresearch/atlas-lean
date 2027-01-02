/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.TwistedFlags

namespace FreeGroup.FixedInertia.Tests

-- Even with the trivial automorphism, swapping the two factors fixes no triangle orbit.
private def square : Twist Bool (FreeGroup Bool) 2 :=
  ⟨.ofFreeGroup Bool, 1, one_pow _⟩

example (t : square.Cell 2) :
    square.rotation 2 (square.orbit t) ≠ square.orbit t :=
  square.rotation_ne 0 _

-- Every two-cycle on these orbits bounds.
example (x : square.Orbits 2 →₀ ZMod 2) (h : square.d 1 x = 0) :
    ∃ y, square.d 2 y = x :=
  square.d_exact 0 x h

end FreeGroup.FixedInertia.Tests
