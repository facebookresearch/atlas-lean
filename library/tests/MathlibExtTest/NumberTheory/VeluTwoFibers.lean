/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VeluTwoFibers
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

example : (2 : ℚ) + 6 / (2 - 0) = 3 + 6 / (3 - 0) :=
  (WeierstrassCurve.velu_two_x_fibers (by norm_num) (by norm_num)).2 (Or.inr (by norm_num))
