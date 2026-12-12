/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmoothedMarginTemperature
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example :
    let L := fun s : ℝ => log (1+exp (-s*2))+(1/5)*2*s
    ∃ t>0,exp (2*t)=4 ∧ ∀ s,L t≤L s := by
  intro L
  obtain ⟨t,pt,eq,better,_,_⟩ := smoothed_margin_temperature (I := Unit) (fun _ => 1)
    (fun _ => 2) (by simp) (by simp) () (by simp) (1/5) (by constructor <;> norm_num)
  refine ⟨t,pt,?_,fun s => by simpa only [Fintype.sum_unique,mul_one,one_mul] using (better s).1⟩
  norm_num at eq; field_simp at eq; linarith only [eq]
