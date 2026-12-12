/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TripleSwapMarkovBlocks
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let P := fun i j : Bool => if i=j then (0:ℝ) else 1
    (∀ i j, (1/2:ℝ)*P i j=(1/2)*P j i) ∧
      ¬(∀ i j k,(1/2:ℝ)*P i j*P j k=(1/2)*P j i*P i k) := by
  intro P
  have char := triple_swap_markov_blocks (fun _ : Bool => (1/2:ℝ)) P (by norm_num)
    (by intro i; cases i <;> norm_num [P,Fintype.sum_bool])
    (by intro j; cases j <;> norm_num [P,Fintype.sum_bool])
  refine ⟨fun i j => by cases i <;> cases j <;> norm_num [P],fun swap => ?_⟩
  have e := char.mp swap false true
  have diff : P false≠P true := by intro same; have z := congrFun same false; norm_num [P] at z
  rw [ite_eq_right diff] at e; norm_num [P] at e
