/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.RandomPolynomialAgreement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! # Finite-field checks for the exact agreement count -/

open MathlibExt.Combinatorics.Coding.RandomPolynomialAgreement

-- Nine degree-below-two messages over F₃, with agreement probability 4/9 per message.
example : meanCount (ZMod 3) 2 2 1 = 4 := by
  rw [meanCount_eq]; norm_num [ZMod.card, Nat.choose]

-- No indexed samples: all messages match exactly zero positions.
example : meanCount (ZMod 3) 0 2 0 = 9 := by rw [meanCount_eq]; norm_num [ZMod.card]

-- More requested matches than samples.
example : meanCount (ZMod 3) 2 2 3 = 0 := by rw [meanCount_eq]; norm_num [ZMod.card, Nat.choose]

-- A genuine failure of a uniform one-third simplification: with four independent binary
-- pairs the exact mean is 1/2, whereas the unrestricted simplified expression is 4/3.
example : meanCount (ZMod 2) 4 1 1 = 1/2 ∧ meanCount (ZMod 2) 4 1 1 < 4/3 := by
  rw [meanCount_eq]; norm_num [ZMod.card, Nat.choose]

example : (2:ℝ) * (2/(2*1))^1 / 3 ≤ meanCount (ZMod 2) 2 1 1 := by
  simpa only [ZMod.card, Nat.cast_ofNat, Nat.cast_one, pow_one] using
    meanCount_lower (ZMod 2) 2 1 1 (by decide) (by decide) (by decide)
