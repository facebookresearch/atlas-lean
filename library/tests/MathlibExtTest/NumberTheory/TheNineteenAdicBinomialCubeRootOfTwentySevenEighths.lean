/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheNineteenAdicBinomialCubeRootOfTwentySevenEighths

open MetaMathlibExt PadicInt

example : letI : Fact (Nat.Prime 19) := ⟨by decide⟩
    ∃ s : ℤ_[19], toZModPow 2 s = 77 ∧ toZModPow 3 s = 799 := by
  obtain ⟨s,_,_,_,_,_,_,A,_,B,_⟩ := the_nineteen_adic_binomial_cube_root_of_twenty_seven_eighths.1
  exact ⟨s,A,B⟩
