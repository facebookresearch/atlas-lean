/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PureCubicCrtMinusFourAndNegativeSquare

open MetaMathlibExt NumberField Ideal
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 3)
    (θ : K) (h : θ ^ 3 = 2) : ∃ t : 𝓞 K, (t : K) = θ ∧
      (span ({3, t + 4} : Set (𝓞 K))).IsPrime ∧ (span ({5, t + 7} : Set (𝓞 K))).IsPrime := by
  obtain ⟨t,E,P,Q,_⟩ := pure_cubic_crt_minus_four_and_negative_square hK θ h
  exact ⟨t,E,P,Q⟩
