/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RandomSignPolynomialZeros
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for zeros of sign polynomials
-/

open Polynomial MathlibExt.Analysis.AMR22Problem4015Wanted

example : conjecture := conjecture_holds

example : signPoly 0 (fun _ => false) = 0 := by simp [signPoly]

-- The shift of the exponents adds the root at zero, but a root on the circle is not counted.
example : discRootCount (signPoly 2 (fun _ => true)) = 1 := by
  have he : signPoly 2 (fun _ => true) = X * (X - C (-1 : ℂ)) := by
    simp [signPoly, Fin.sum_univ_two]
    ring
  rw [he, discRootCount, roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)),
    roots_X, roots_X_sub_C]
  simp

-- Counting the distinct zeros instead of the multiset would lose a root here.
example : discRootCount (X ^ 2) = 2 := by
  simp [discRootCount, two_smul, Multiset.filter_singleton]
