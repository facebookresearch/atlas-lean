/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StickyWindowMaxInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (m : ℕ) (u : ℝ) (x : Bool → ℝ) (hu : u∈Set.Ico (0:ℝ) 1)
    (hx : ∀ i,x i∈Set.Ioo (0:ℝ) 1)
    (low : (x false*(u+(1-u)*x false)^(m+1),x false*(u+(1-u)*x false)^(m+1+1))=(1/8,1/16))
    (high : (x true*(u+(1-u)*x true)^(m+1),x true*(u+(1-u)*x true)^(m+1+1))=(1/3,2/9)) :
    m=0 ∧ u=1/3 ∧ x false=1/4 ∧ x true=1/2 := by
  let p := fun b : Bool => if b then (1/2:ℝ) else 1/4
  have z := ((sticky_window_max_inverse 0 (1/3) p (by constructor <;> norm_num)
    (by intro i; cases i <;> constructor <;> norm_num [p]) (by norm_num [p])).1 m u x hu hx).mp
  obtain ⟨len,ret,rates⟩ := z (by intro i; cases i <;> norm_num [p,low,high])
  exact ⟨len,ret,by rw [rates]; rfl,by rw [rates]; rfl⟩
