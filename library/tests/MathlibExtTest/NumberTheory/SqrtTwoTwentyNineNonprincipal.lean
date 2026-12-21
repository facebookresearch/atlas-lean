/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtTwoTwentyNineNonprincipal

open MetaMathlibExt NumberField Ideal
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (ht : t ^ 2 = 229) : ∃ w : 𝓞 K, ¬ (span ({3,w} : Set (𝓞 K))).IsPrincipal := by
  obtain ⟨w,_,_,_,_,h,_⟩ := sqrt_229_primes_above_three_nonprincipal hK t ht
  exact ⟨w,h⟩
