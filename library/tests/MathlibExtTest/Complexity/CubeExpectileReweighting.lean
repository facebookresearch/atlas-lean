/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeExpectileReweighting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p f : BoolCube n → ℝ) (hp : ∀ x,0≤p x) (mass : (∑ x,p x)=1) :
    ∃ t : ℝ,t=∑ x,p x*f x ∧ ∀ s : ℝ,
      (∑ x,p x*((1:ℝ)*max (f x-s) 0-max (s-f x) 0))=0 ↔ s=t := by
  obtain ⟨t,crit,mx,_⟩ := cube_expectile_reweighting p f 1 le_rfl hp mass
  obtain ⟨w,ok,mean⟩ := mx.1; have one x : w x=1 := le_antisymm (ok x).2 (ok x).1
  refine ⟨t,?_,crit⟩; simpa only [one,mul_one,mass,div_one] using mean.symm
