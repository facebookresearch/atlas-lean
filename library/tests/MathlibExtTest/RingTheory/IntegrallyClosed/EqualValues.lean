/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.IntegrallyClosed.EqualValues
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Batteries.Tactic.Lint

open Polynomial

-- The description includes polynomials that do not vanish at either point.
example : (X ^ 5 - X + 1 : (ZMod 2)[X]) ∈
    Algebra.adjoin (ZMod 2) ({X * (X - 1), X ^ 2 * (X - 1)} : Set (ZMod 2)[X]) := by
  apply ((equalValues_seminormal_not_isIntegrallyClosed (ZMod 2)).1 _).mpr
  simp

-- Testing the square alone would not suffice: the two endpoint values have opposite signs.
example :
    let A := Algebra.adjoin ℚ ({X * (X - 1), X ^ 2 * (X - 1)} : Set ℚ[X])
    (1 - 2 * X : ℚ[X]) ^ 2 ∈ A ∧ (1 - 2 * X : ℚ[X]) ∉ A := by
  intro A
  have mem := (equalValues_seminormal_not_isIntegrallyClosed ℚ).1
  rw [mem, mem]
  norm_num

-- Use witnesses for both powers in characteristic two, without extracting a square root.
example :
    let A := Algebra.adjoin (ZMod 2) ({X * (X - 1), X ^ 2 * (X - 1)} : Set (ZMod 2)[X])
    let ι := algebraMap A (FractionRing A)
    ∀ (x : FractionRing A) (a b : A), x ^ 2 = ι a → x ^ 3 = ι b → ∃ c : A, x = ι c := by
  intro A ι x a b ha hb
  obtain ⟨c, hc⟩ := (equalValues_seminormal_not_isIntegrallyClosed (ZMod 2)).2.1 x
    ⟨a, ha.symm⟩ ⟨b, hb.symm⟩
  exact ⟨c, hc.symm⟩

example : ¬ IsIntegrallyClosed
    (Algebra.adjoin (ZMod 3) ({X * (X - 1), X ^ 2 * (X - 1)} : Set (ZMod 3)[X])) :=
  (equalValues_seminormal_not_isIntegrallyClosed (ZMod 3)).2.2

#print axioms Polynomial.equalValues_seminormal_not_isIntegrallyClosed
#lint only unusedArguments in MathlibExt.RingTheory.IntegrallyClosed.EqualValues
