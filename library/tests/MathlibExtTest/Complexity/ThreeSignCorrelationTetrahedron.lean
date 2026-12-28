/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeSignCorrelationTetrahedron
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open BooleanCube

example (a b c : ℝ) (bad : 1+a+b+c < 0) (p : Bool → Bool → Bool → ℝ) :
    let E := fun (f : Bool → Bool → Bool → ℝ) => ∑ x,∑ y,∑ z,p x y z*f x y z
    ¬ ((∀ x y z,0 ≤ p x y z) ∧ E (fun _ _ _ => 1)=1 ∧ E (fun x y _ => cubeVal x*cubeVal y)=a ∧
      E (fun x _ z => cubeVal x*cubeVal z)=b ∧ E (fun _ y z => cubeVal y*cubeVal z)=c) := by
  intro E h
  have e := (three_sign_correlation_tetrahedron a b c).2.1.mp ⟨p,h⟩ true true
  simp only [cubeVal_true,mul_one] at e; linarith
