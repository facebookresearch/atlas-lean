/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open WithLp

/-- **Gradient energy and influence of a query score.**
Take a real score on the uniform $n$-bit cube. At each input form the Euclidean vector
whose coordinate is half the score difference between setting that bit positively and
negatively, with the other bits unchanged. Total influence is its mean squared norm.
For a sign-valued score, its squared norm at each individual input counts the bits whose
flip changes the answer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, equation (2.4), Definition 2.34, and Proposition 2.35, p. 51. -/
theorem query_gradient_energy {n : ℕ} (f : BoolCube n → ℝ) :
    let G := fun x : BoolCube n => (toLp 2 fun i =>
      (f (Function.update x i true) - f (Function.update x i false)) / 2 : EuclideanSpace ℝ (Fin n))
    boolTotalInfluence f = (𝔼 x, ‖G x‖ ^ 2) ∧ ((∀ x, f x = 1 ∨ f x = -1) →
      ∀ x, ‖G x‖ ^ 2 = ((univ.filter fun i => f (flipCoord x i) ≠ f x).card : ℝ)) := by
  classical
  intro G
  have edge x i : (G x i)^2 = ((f x-f (flipCoord x i))/2)^2 := by
    have self := Function.update_eq_self i x
    dsimp only [G,flipCoord,ofLp_toLp]; cases h : x i <;> rw [h] at self <;> simp [self]; ring
  constructor
  · simp only [EuclideanSpace.real_norm_sq_eq,edge,expect_sum_comm,boolTotalInfluence,boolInfluence]
  · intro sg x; rw [EuclideanSpace.real_norm_sq_eq,card_filter]; push_cast; apply sum_congr rfl
    intro i _; rw [edge]
    rcases sg x with a|a <;> rcases sg (flipCoord x i) with b|b <;> norm_num [a,b]

end BooleanCube
