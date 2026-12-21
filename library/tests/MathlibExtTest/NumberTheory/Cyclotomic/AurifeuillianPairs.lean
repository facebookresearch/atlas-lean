/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Cyclotomic.AurifeuillianPairs
import Mathlib.Tactic.NormNum

example : (1 : ℤ)^10 - 5^5 = (1-5)*71*11 := by
  convert (Int.aurifeuillian_factorizations (1 : ℤ)).2.1 using 1; norm_num
example : IsCoprime (31 : ℤ) 7 := Int.coprime_aurifeuillian_three (x := 4) (by decide)

example : (1 : ℤ)^14 + 7^7 = (1+7)*911*113 := by
  convert (Int.aurifeuillian_factorizations (1 : ℤ)).2.2 using 1; norm_num
