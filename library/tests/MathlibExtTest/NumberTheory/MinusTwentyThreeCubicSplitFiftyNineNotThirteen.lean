/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusTwentyThreeCubicSplitFiftyNineNotThirteen

open MetaMathlibExt NumberField
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (h : θ ^ 2 = -23) : ¬ ∃ x : 𝓞 K, Algebra.norm ℤ x = 13 := by
  rintro ⟨x,hx⟩
  exact (minus_twenty_three_cubic_split_fifty_nine_not_thirteen hK θ h).2.2.1 x hx

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (h : θ ^ 2 = -23) :
    (Polynomial.X : Polynomial (ZMod 59)) ^ 3 - Polynomial.X + 1 =
      (Polynomial.X + 4) * (Polynomial.X + 13) * (Polynomial.X - 17) :=
  (minus_twenty_three_cubic_split_fifty_nine_not_thirteen hK θ h).2.1

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (h : θ ^ 2 = -23) : ∃ z : 𝓞 K, (z : K) = 6 + θ ∧ Algebra.norm ℤ z = 59 :=
  (minus_twenty_three_cubic_split_fifty_nine_not_thirteen hK θ h).2.2.2
