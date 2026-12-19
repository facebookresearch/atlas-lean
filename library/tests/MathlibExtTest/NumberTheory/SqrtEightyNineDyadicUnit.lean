/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtEightyNineDyadicUnit

open MetaMathlibExt NumberField
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (ht : t ^ 2 = 89) (σ : K →+* ℝ) (hs : 0 < σ t) :
    ∃ w : 𝓞 K, IsUnit (447 + 106*w) := by
  obtain ⟨w,_,_,_,h,_⟩ := sqrt_eighty_nine_dyadic_unit_identity hK t ht σ hs
  exact ⟨w,h⟩
