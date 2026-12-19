/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicIdealsSqrtSeventeen

open MetaMathlibExt
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (hθ : θ ^ 2 = 17) : ∃ w : 𝓞 K, (Ideal.span ({2,w} : Set (𝓞 K))).IsPrime := by
  obtain ⟨w,_,hp,_⟩ := sqrt_seventeen_dyadic_principal_square hK θ hθ
  exact ⟨w,hp⟩
