/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TruncatedLifetimeCentroidSplit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example :
    let m := fun z : ℝ => 1-z/(exp z-1)
    ∃ x∈Set.Ioo (0:ℝ) 2,x=m x+m (2-x) ∧ x≠1 := by
  intro m; obtain ⟨x,hx,root,_⟩ := truncated_lifetime_centroid_split 2 (by norm_num)
  have e := (root x hx).mpr rfl; refine ⟨x,hx,e,?_⟩; rintro rfl
  norm_num at e; have p : 0<exp 1-1 := sub_pos.mpr (one_lt_exp_iff.mpr zero_lt_one)
  field_simp [p.ne'] at e; linarith only [e,exp_one_lt_three]
