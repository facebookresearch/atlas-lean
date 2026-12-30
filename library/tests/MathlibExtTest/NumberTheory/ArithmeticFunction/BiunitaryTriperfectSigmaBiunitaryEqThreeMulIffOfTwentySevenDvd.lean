/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectSigmaBiunitaryEqThreeMulIffOfTwentySevenDvd

open MetaMathlibExt

example : sigmaBiunitary 2160 = 3 * 2160 :=
  (sigmaBiunitary_eq_three_mul_iff_of_twentySeven_dvd 2160 (by decide) (by decide)).2 rfl

example : sigmaBiunitary 4320 ≠ 3 * 4320 := by
  intro h
  exact (by decide : (4320 : ℕ) ≠ 2160)
    ((sigmaBiunitary_eq_three_mul_iff_of_twentySeven_dvd 4320 (by decide) (by decide)).1 h)
