/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PrefixParityWeightInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let A := fun w : ℕ → ℝ => Nat.twoStepInduction (motive := fun _ => ℝ) (w 0) (w 1)
      (fun k u _ => w (k+2)+u)
    ∃ f : ℕ → ℝ,f 0=1 ∧ f 1=2 ∧ f 2=3 ∧
      ∀ k,A f (k+1)/(A f k+A f (k+1))=2/3 := by
  intro A
  have r := prefix_parity_weight_inverse (fun _ => 2/3) (by intro k; constructor <;> norm_num)
  have z := r.2.1 (by intro k; norm_num)
  let H := fun k : ℕ => ∏ _j∈range k, ((2/3:ℝ)/(1-2/3))
  let f := fun k : ℕ => match k with
    | 0 => (1:ℝ)
    | 1 => H 1
    | j+2 => H (j+2)-H j
  refine ⟨f,rfl,?_,?_,z.2.2⟩ <;> norm_num [f,H,prod_range_succ]
