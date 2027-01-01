/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.HopfAlgebra.AntipodeSquareDifference

/-!
# Tests for the difference between the identity and the antipode square

- The value at $x$ is $x - S(S(x))$.
- The unit is fixed by the antipode, so $D(1) = 0$.
- Powers of $D$ are composition powers: $D^{j+1}(x) = D(D^j(x))$.
-/

open HopfAlgebra

namespace MathlibExtTest.RingTheory.HopfAlgebra.AntipodeSquareDifference

variable (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]

example (x : H) : antipodeSquareDifference k H x = x - antipode k (antipode k x) := rfl

example : antipodeSquareDifference k H 1 = 0 := by
  change (1 : H) - antipode k (antipode k (1 : H)) = 0
  rw [antipode_one, antipode_one, sub_self]

example (j : ℕ) (x : H) : (antipodeSquareDifference k H ^ (j + 1)) x =
    antipodeSquareDifference k H ((antipodeSquareDifference k H ^ j) x) := by
  rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]

end MathlibExtTest.RingTheory.HopfAlgebra.AntipodeSquareDifference
