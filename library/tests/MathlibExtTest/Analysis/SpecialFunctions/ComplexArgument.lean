/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.ComplexArgument

/-!
# Tests for arguments of a complex number

* Every real number is an argument of `0`.
* `π / 2` and `π / 2 + 2 π` are arguments of `I`.
* `0` is not an argument of `-1`, while `π` is.
* The arguments of `1` include `6 π`.
-/

open Complex Real MathlibExt.Analysis.SpecialFunctions

example : IsArgument 0 (Real.sqrt 2) := isArgument_zero _

example : IsArgument I (π / 2) := by
  simpa using isArgument_arg I

example : IsArgument I (π / 2 + 2 * π) :=
  (isArgument_iff_exists_int I_ne_zero).mpr ⟨1, by simp⟩

example : ¬ IsArgument (-1) 0 := by
  rw [isArgument_iff_exists_int (by norm_num)]
  rintro ⟨k, hk⟩
  rw [arg_neg_one] at hk
  have h : (1 + 2 * k : ℝ) = 0 := by nlinarith [Real.pi_pos]
  have h' : (1 + 2 * k : ℤ) = 0 := by exact_mod_cast h
  omega

example : IsArgument (-1) π := by
  simpa using isArgument_arg (-1)

example : IsArgument 1 (6 * π) :=
  (isArgument_iff_exists_int one_ne_zero).mpr ⟨3, by simp; ring⟩
