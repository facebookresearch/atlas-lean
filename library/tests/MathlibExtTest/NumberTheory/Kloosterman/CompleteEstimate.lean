/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.CompleteEstimate
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open MetaMathlibExt.Kloosterman

example (a : ℕ) :
    ‖complete (ZMod.stdAddChar (N := 12)) a 6‖ ≤
      (Nat.divisors 12).card * Real.sqrt 12 * Real.sqrt 6 := by
  have he := norm_complete (n := 12) _ ZMod.injective_stdAddChar a 6
  norm_num at he
  exact he
