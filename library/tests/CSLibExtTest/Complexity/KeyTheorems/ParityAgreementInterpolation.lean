/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.ParityAgreementInterpolation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Tests on two different agreement sets and the zero-dimensional sign cube -/

open MvPolynomial ParityAgreement

namespace CSLibExtTest.ParityAgreementInterpolation

private abbrev T := Fin 3 → Bool
private def evenSet : Set T := {x | ∏ i, signPoint x i = 1}

-- Every table on the even-parity half of the 3-cube is already affine, since the constant
-- one represents sign parity there. The two test points show this is not singleton interpolation.
example (F : evenSet → ZMod 3) : ∃ p : MvPolynomial (Fin 3) (ZMod 3), p.totalDegree ≤ 1 ∧
    (∀ i, p.degreeOf i ≤ 1) ∧ ∀ x : evenSet, eval (signPoint x.val) p = F x := by
  apply interpolate (g := 1) (d := 0) (by simp)
  intro x hx
  exact (map_one _).trans hx.symm

example : (fun _ => false) ∈ evenSet ∧ (fun i : Fin 3 => decide (i ≠ 0)) ∈ evenSet ∧
    (fun _ => true) ∉ evenSet := by
  simp only [evenSet, Set.mem_ofPred_eq, Fin.prod_univ_three, signPoint]
  decide

-- A nonconstant degree-one sign approximant: the last two signs cancel when their bits agree.
private def equalLast : Set T := {x | x 1 = x 2}

example (F : equalLast → ZMod 3) : ∃ p : MvPolynomial (Fin 3) (ZMod 3), p.totalDegree ≤ 2 ∧
    (∀ i, p.degreeOf i ≤ 1) ∧ ∀ x : equalLast, eval (signPoint x.val) p = F x := by
  apply interpolate (g := X 0) (d := 1) (by simp)
  intro x hx
  change x 1 = x 2 at hx
  rw [eval_X, Fin.prod_univ_three]
  cases h : x 2 <;> simp [signPoint, hx, h]

-- Test the conversion from zero-one parity, including the degenerate empty product.
private abbrev emptyCube := (Set.univ : Set (Fin 0 → Bool))

example (F : emptyCube → ZMod 3) :
    ∃ p : MvPolynomial (Fin 0) (ZMod 3), p.totalDegree ≤ 0 ∧ (∀ i, p.degreeOf i ≤ 1) ∧
      ∀ x : emptyCube, eval (signPoint x.val) p = F x := by
  apply interpolate_on_parity (q := 0) (by simp)
  simp

end CSLibExtTest.ParityAgreementInterpolation
