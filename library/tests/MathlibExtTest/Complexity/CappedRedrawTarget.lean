/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CappedRedrawTarget
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun _ : Bool => (1/2:ℝ)
    let q := fun b : Bool => if b then (7/8:ℝ) else 1/8
    let S := fun g : Bool → ℝ => ∑ i,p i*(1-g i)
    ∃ g : Bool → ℝ,(∀ i,g i∈Set.Icc (0:ℝ) 1) ∧
      ∀ i,p i*((∑ j∈range 2,(S g)^j)*g i+(S g)^2)=q i := by
  intro p q S
  obtain ⟨s,hs,eq,uniq,feas,_⟩ := capped_redraw_target p q (by simp [p]) (by norm_num [p])
    (by norm_num [q]) 2 (by decide) false true (by intro i; cases i <;> norm_num [q,p])
    (by intro i; cases i <;> norm_num [q,p]) (by norm_num [q,p]) (by norm_num [q,p])
  have half := (uniq (1/2) (by norm_num)).mp (by norm_num [p,q,sum_range_succ])
  apply feas.mpr; rw [←half]; norm_num [p,q]
