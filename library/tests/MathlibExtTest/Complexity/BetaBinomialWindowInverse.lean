/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BetaBinomialWindowInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (n : ℕ) (hn : 5≤n) (A B : ℝ) (pA : 0<A) (pB : 0<B)
    (read : ∀ j∈({1,2,3}:Finset ℝ),((n:ℝ)-j)*(A+j)/(n+B-1-j)=
      (if j=1 then (5/2:ℝ) else if j=2 then 20/7 else 3)) : n=6 ∧ A=3 ∧ B=4 := by
  have h := (beta_binomial_window_inverse 6 (by decide) 3 4 (by norm_num) (by norm_num)
    n hn A B pA pB).1.mp (by
      intro j hj; have z := read j hj; simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> norm_num at z ⊢ <;> exact z)
  obtain ⟨a,b,n'|bad⟩ := h
  · exact ⟨n'.symm,a,b⟩
  · norm_num at bad

example : ∀ j∈({1,2,3}:Finset ℝ),(8-j)*(2+j)/(8+1-1-j)=(6-j)*(2+j)/(6+1-1-j) := by
  intro j hj; simp only [mem_insert,mem_singleton] at hj; rcases hj with rfl|rfl|rfl <;> norm_num
