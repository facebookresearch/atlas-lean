/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeConditionalUpdateReversibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p : BoolCube n → ℝ) (s : Fin n → ℝ) (q : Fin n → BoolCube n → ℝ)
    (hp : ∀ x,0<p x) (hs : ∀ i,0<s i) (hq : ∀ i x,q i x∈Set.Ioo (0:ℝ) 1)
    (i : Fin n) (x : BoolCube n) (lo : x i=false)
    (bad : q i x≠p (Function.update x i true)/(p x+p (Function.update x i true))) :
    let F := fun j z => s j*p z*q j z
    let B := fun j z => s j*p (Function.update z j true)*(1-q j z)
    0<∑ j,∑ z with z j=false,(F j z-B j z)*Real.log (F j z/B j z) := by
  intro F B; obtain ⟨_,nn,crit,_⟩ := cube_conditional_update_reversibility p s q hp hs hq
  exact nn.lt_of_ne (fun e => bad (crit.mp e.symm i x (by simp [lo])))
