/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.CoprimeSubstitution

/-!
# Zero inputs in coprime polynomial substitution
-/

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K] {h : K[X]} {c : K}

example (hh : 0 < h.natDegree) (hc : c ≠ 0) :
    gcd ((0 : K[X]).comp h) ((C c).comp h) = 1 := by
  apply gcd_comp_eq_one hh
  rwa [gcd_zero_left, normalize_eq_one, isUnit_C, isUnit_iff_ne_zero]

example (hh : 0 < h.natDegree) (hc : c ≠ 0) :
    gcd ((C c).comp h) ((0 : K[X]).comp h) = 1 := by
  apply gcd_comp_eq_one hh
  rwa [gcd_zero_right, normalize_eq_one, isUnit_C, isUnit_iff_ne_zero]

example : gcd (0 : K[X]) 0 ≠ 1 := by simp
