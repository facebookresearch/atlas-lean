/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA374605

/-!
# Tests for prime-cube divisibility of the weighted Apéry sum
-/

namespace MathlibExtTest.NumberTheory.OeisA374605

open MathlibExt.NumberTheory.OeisA374605Wanted

example : 11 ^ 3 ∣ weightedAperyBinomialSum 9 :=
  apery_weighted_interval_prime_cube_divisibility_holds 11 (by decide)
    (by decide) 9 (by decide) (by decide)

example : 13 ^ 3 ∣ weightedAperyBinomialSum 10 :=
  apery_weighted_interval_prime_cube_divisibility_holds 13 (by decide)
    (by decide) 10 (by decide) (by decide)

end MathlibExtTest.NumberTheory.OeisA374605
