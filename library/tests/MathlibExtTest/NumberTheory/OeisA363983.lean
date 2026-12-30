/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA363983

/-!
# Alternating triple-binomial congruences modulo 5³ and 7⁶

The first example evaluates the smaller sum at 2. The second compares two successive
positive powers of 7 with the odd multiplier 3.
-/

namespace MathlibExtTest.NumberTheory.OeisA363983

open MathlibExt.NumberTheory.OeisA363983Wanted

example : alternatingTripleBinomialSum 10 ≡ 14 [ZMOD 125] := by
  have h := alternating_triple_binomial_supercongruence_holds 5 2 1
    (by decide) (by decide) (by decide) (by decide)
  change alternatingTripleBinomialSum 10 ≡ alternatingTripleBinomialSum 2 [ZMOD 125] at h
  rwa [show alternatingTripleBinomialSum 2 = 14 by decide] at h

example : alternatingTripleBinomialSum 147 ≡ alternatingTripleBinomialSum 21 [ZMOD 117649] :=
  alternating_triple_binomial_supercongruence_holds 7 3 2
    (by decide) (by decide) (by decide) (by decide)

end MathlibExtTest.NumberTheory.OeisA363983
