/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HermiteRaisingProductExpansion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial

example (n : ℕ) :
    hermite 1 * hermite n = hermite (n+1) + C (n : ℤ)*hermite (n-1) := by
  have h := (hermite_raising_product_expansion 1).2 n
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_self,Nat.choose_zero_right,
    Nat.descFactorial_zero,Nat.descFactorial_one,mul_one,one_mul,Nat.cast_one,map_one,
    Nat.sub_zero,Nat.sub_self] at h
  simpa [mul_comm,Nat.add_comm] using h
