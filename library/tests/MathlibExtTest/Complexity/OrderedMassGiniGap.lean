/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrderedMassGiniGap
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let w := fun _ : ℕ => (1/3:ℝ); let x := fun i : ℕ => (i:ℝ)^2
    let E := fun f : ℕ → ℝ => ∑ i∈range 3,w i*f i
    (E (fun i => E (fun j => |x i-x j|)))^2 <
      4*((1-∑ i∈range 3,(w i)^3)/3)*E (fun i => (x i-E x)^2) := by
  intro w x E
  have z := ordered_mass_gini_gap 3 (by decide) w x (by intro i hi; norm_num [w])
    (by norm_num [w,sum_range_succ]) (fun i j h => by dsimp [x]; gcongr)
  apply z.2.1.lt_of_ne; intro tie; obtain ⟨c,hc⟩ := z.2.2.2.mp tie
  have l := hc 0 (by decide); have m := hc 1 (by decide)
  norm_num [x,w,sum_range_succ] at l m
