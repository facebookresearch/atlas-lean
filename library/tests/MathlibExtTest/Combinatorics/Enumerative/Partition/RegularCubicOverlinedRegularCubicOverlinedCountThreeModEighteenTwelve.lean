/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreeModEighteenTwelve

/-!
# Tests for the congruences modulo 18 and 12

Each branch of the congruence theorem is specialized at `n = 1`.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreeModEighteenTwelve

open MetaMathlibExt

example : (18 : ℤ) ∣ regularCubicOverlinedCount 3 13 := by
  simpa using (regularCubicOverlinedCount_three_mod_eighteen_twelve 1).1

example : (12 : ℤ) ∣ regularCubicOverlinedCount 3 27 := by
  simpa using (regularCubicOverlinedCount_three_mod_eighteen_twelve 1).2.1

example : (12 : ℤ) ∣ regularCubicOverlinedCount 3 31 := by
  simpa using (regularCubicOverlinedCount_three_mod_eighteen_twelve 1).2.2

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreeModEighteenTwelve
