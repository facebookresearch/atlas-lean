/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.Algebra.Polynomial.ScalingOrbit

open Polynomial

-- The nonconstant polynomial X² is fixed by the nonidentity unit −1 over the field of order 3.
example (x : ZMod 3) : (X ^ 2).eval (-x) = (X ^ 2).eval x := by
  simpa only [Units.coe_neg_one, neg_one_mul] using
    (ScalingOrbit.invariant (-1 : (ZMod 3)ˣ) (by decide) (X ^ 2) (by simp)).1 x

-- Both the starting point and the next point lie in the indicated range of exponents.
example (f : (ZMod 3)[X]) (h : f.comp (-X) = f) :
    f.eval ((-1) ^ (0 : ℕ)) = f.eval 1 ∧ f.eval (-1) = f.eval 1 := by
  have powers := (ScalingOrbit.invariant (-1 : (ZMod 3)ˣ) (by decide) f (by simpa)).2
  have h1 : 1 < orderOf (-1 : (ZMod 3)ˣ) := by
    simp [ZMod.ringChar_zmod_n]
  exact ⟨powers 0 (orderOf_pos _), by simpa only [Units.coe_neg_one, pow_one] using powers 1 h1⟩
