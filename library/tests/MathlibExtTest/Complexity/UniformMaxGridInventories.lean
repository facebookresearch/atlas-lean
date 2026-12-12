/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniformMaxGridInventories
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let N := fun _ : ℕ => 1; let d := fun k : ℕ => if k=0 then (3/2:ℝ) else 1/4
    let F := fun (u : ℕ → ℕ → ℝ) (k : ℕ) => ∏ j∈range 2,∏ i∈range (N j),
      min 1 (Real.exp ((k:ℝ)-j-u j i))
    (∃ u : ℕ → ℕ → ℝ,(∀ j<2,∀ i<N j,u j i∈Set.Ioo 0 1) ∧
      ∀ k<2,Real.log (F u (k+1))-Real.log (F u k)=d k) ∧
      ∀ u : ℕ → ℕ → ℝ,(∀ j<2,∀ i<N j,u j i∈Set.Ioo 0 1) →
        (∀ k<2,Real.log (F u (k+1))-Real.log (F u k)=d k) → u 0 0=1/2 ∧ u 1 0=1/4 := by
  intro N d F; have z := uniform_max_grid_inventories 2 N d
  have c0 : (({0,1}:Finset ℕ).filter (fun x => 0<x)).card=1 := by decide
  have c1 : (({0,1}:Finset ℕ).filter (fun x => 1<x)).card=0 := by decide
  refine ⟨z.2.mpr (fun k hk => by interval_cases k <;> norm_num [N,d,show range 2=({0,1}:Finset ℕ) by decide,sum_range_succ,c0,c1]),?_⟩
  intro u hu data; have h := ((z.1 u hu).2.mp data)
  have a := h 0 (by decide); have b := h 1 (by decide)
  norm_num [N,d,show range 2=({0,1}:Finset ℕ) by decide,sum_range_succ,c0,c1] at a b; exact ⟨a,b⟩
