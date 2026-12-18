/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeSquareEllipticBijection
import Mathlib.Tactic.NormNum

example : (Rat.threeSquareProgressionEquiv 24 (by norm_num) ⟨(1, 5, 7), by norm_num⟩).1 =
    (72, -576) := by
  rw [Rat.threeSquareProgressionEquiv_apply] <;> norm_num
