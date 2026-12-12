/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeJitterCumulantInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (V K : Fin 3 → ℝ) (v : V=![2,3,5]) (k : K=![1,-5,-29])
    (a b c : ℝ) (z : Fin 3 → ℝ) (obs : (fun i => a+z i)=V)
    (four : (fun i => b+c*(z i)^2)=K) : a=1 ∧ b=3 ∧ c= -2 ∧ z=![1,2,4] := by
  let x : Fin 3 → ℝ := ![1,2,4]
  have iden := (three_jitter_cumulant_inverse 1 3 (-2) x (by norm_num)
    (by norm_num [x]) (by norm_num [x])).2.2.2.2.1 a b c z
  apply iden.mp
  constructor
  · dsimp only; rw [obs,v]; funext i; fin_cases i <;> norm_num [x]
  · dsimp only; rw [four,k]; funext i; fin_cases i <;> norm_num [x]

example : (∀ x∈({3,4}:Finset ℝ),(3:ℝ)-2*(x-2)^2=29/5-6/5*(x-1)^2) ∧
    (3:ℝ)-2*(6-2)^2≠29/5-6/5*(6-1)^2 := by
  constructor
  · intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> norm_num
  · norm_num
