/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddProgressionNonsquare

open MathlibExt.NumberTheory

example : ¬ IsSquare ((199 : ℤ) * 201) := by
  apply not_isSquare_mul_of_short_odd_progression (m := 197) (t := 4) (i := 1) (j := 2)
  all_goals decide

example : ¬ IsSquare ((199 : ℤ) * 257) := by
  apply not_isSquare_mul_of_short_odd_progression (m := 197) (t := 60) (i := 1) (j := 30)
  all_goals decide

example : ¬ IsSquare ((1059 : ℤ) * 1061) := by
  apply not_isSquare_mul_of_short_odd_progression (m := 1001) (t := 60) (i := 29) (j := 30)
  all_goals decide

#print axioms not_isSquare_mul_of_short_odd_progression
