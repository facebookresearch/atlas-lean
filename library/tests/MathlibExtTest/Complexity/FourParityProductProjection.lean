/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourParityProductProjection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Check the one-sided excess used by the fit against half the full absolute
-- distance by summing product and parity weights (probabilities for biases
-- in [0,1]). No parity marginal of the fitted product is imposed here.
example (a b c d : ℝ) :
    let B := fun x (i : Bool) => if i then (1-x)/2 else (1+x)/2
    let P := fun i j k l => B a i*B b j*B c k*B d l
    let Q := fun (i j k l : Bool) => if i ^^ j ^^ k ^^ l then (0:ℝ) else 1/8
    let sum := fun (f : Bool → Bool → Bool → Bool → ℝ) => ∑ i,∑ j,∑ k,∑ l,f i j k l
    sum (fun i j k l => |P i j k l-Q i j k l|)/2=sum
      (fun i j k l => max 0 (P i j k l-Q i j k l)) := by
  intro B P Q sum
  have id (x : ℝ) : |x|=2*max 0 x-x := by
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h,max_eq_right h]; ring
    · rw [abs_of_neg h,max_eq_left h.le]; ring
  have mass : sum (fun i j k l => P i j k l-Q i j k l)=0 := by simp [sum,P,Q,B]; ring
  have lin : ∀ f g : Bool → Bool → Bool → Bool → ℝ,
      sum (fun i j k l => 2*f i j k l-g i j k l)=2*sum f-sum g := by
    intro f g; dsimp only [sum]; simp_rw [sum_sub_distrib,←mul_sum]
  simp_rw [id]; rw [lin,mass]; ring
