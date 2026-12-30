/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MissingPlaquetteCorner
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun _ _ : ℕ => (3:ℝ)
    let q := fun i j : ℕ => if i<2 then (if j<2 then (4:ℝ) else 1) else if j<2 then 1 else 7
    let J := ∑ i∈range 3,∑ j∈range 3,(q i j-p i j)*(Real.log (q i j)-Real.log (p i j))
    J=4*(Real.log 7+Real.log 4) ∧ 0<J := by
  intro p q J
  have h := missing_plaquette_corner 0 0 1 1 p q (by intro i _ j _; norm_num [p])
    (by intro i _ j _; dsimp only [q]; split_ifs <;> norm_num)
    (by intro i hi; interval_cases i <;> norm_num [p,q,Finset.sum_range_succ])
    (by intro j hj; interval_cases j <;> norm_num [p,q,Finset.sum_range_succ])
    (by intro i hi j hj nz; interval_cases i <;> interval_cases j <;> norm_num [p,q] at *)
  have diff : ¬∀ i≤2,∀ j≤2,p i j=q i j := by intro all; have bad := all 2 le_rfl 2 le_rfl; norm_num [p,q] at bad
  have pos := h.2 diff; have e := h.1
  change J=_ at e
  norm_num [p,q,Finset.sum_range_succ] at e; refine ⟨?_,?_⟩
  · linear_combination e
  · rw [e]; nlinarith only [Real.log_pos (by norm_num : (1:ℝ)<4),Real.log_pos (by norm_num : (1:ℝ)<7)]
