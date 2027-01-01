/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.IntegrallyClosed.EqualValuesFractionField
import Mathlib.Tactic.NormNum

/-!
# Tests for the seminormal nonnormal domain of polynomials with equal values at zero and one

* Over `ℚ` the polynomial `X ^ 2 - X + 3` lies in the algebra and `X` does not.
* The integral closure of the algebra in its field of fractions contains an element outside the
  algebra.
-/

open Polynomial

-- The description of the algebra decides membership.
example :
    let A := Algebra.adjoin ℚ ({X * (X - 1), X ^ 2 * (X - 1)} : Set ℚ[X])
    (X ^ 2 - X + 3 : ℚ[X]) ∈ A ∧ (X : ℚ[X]) ∉ A := by
  intro A
  have mem := (equalValues_isDomain_seminormal_integralClosure_ne_bot ℚ).2.1
  rw [mem, mem]
  norm_num

-- An element of the field of fractions integral over the algebra but not in it.
example :
    let A := Algebra.adjoin ℚ ({X * (X - 1), X ^ 2 * (X - 1)} : Set ℚ[X])
    ∃ x : FractionRing A, x ∈ integralClosure A (FractionRing A) ∧
      x ∉ Set.range (algebraMap A (FractionRing A)) := by
  intro A
  have h := (equalValues_isDomain_seminormal_integralClosure_ne_bot ℚ).2.2.2.2
  by_contra hcon
  refine h (eq_bot_iff.2 fun x hx => ?_)
  by_cases hx' : x ∈ Set.range (algebraMap A (FractionRing A))
  · obtain ⟨y, rfl⟩ := hx'
    exact Subalgebra.algebraMap_mem _ y
  · exact (hcon ⟨x, hx, hx'⟩).elim
