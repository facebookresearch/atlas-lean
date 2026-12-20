/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtTwoTwentyOneNonprincipalPrimeSquare

open MetaMathlibExt NumberField Ideal
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (ht : θ ^ 2 = 221) : ∃ t : 𝓞 K, ¬ (span ({5, 1 + t} : Set (𝓞 K))).IsPrincipal := by
  obtain ⟨t, _, _, _, _, hn, _⟩ := sqrt_221_nonprincipal_prime_square hK θ ht
  exact ⟨t, hn⟩
