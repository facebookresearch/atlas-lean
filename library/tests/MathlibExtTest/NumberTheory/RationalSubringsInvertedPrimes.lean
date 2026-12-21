/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalSubringsInvertedPrimes

open MetaMathlibExt

example (R : Subring ℚ) (hx : (1/6:ℚ) ∈ R) : (2:ℚ)⁻¹ ∈ R :=
  (rat_subring_prime_denominator_iff R _).1 hx 2 (by decide) (by decide +kernel)
