/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeMultilevelCutNesting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (y : BoolCube n → Fin 3) (w : BoolCube n → ℝ)
    (c : BoolCube n → BoolCube n → ℝ) (hw : ∀ x,0≤w x) (hc : ∀ x z,0≤c x z) :
    let lev := fun (i : Fin 2) => univ.filter fun x => i.val<(y x).val
    let b := fun (A : Finset (BoolCube n)) x => if x∈A then (1:ℝ) else 0
    let cut := fun i A => (∑ x,w x*|b A x-b (lev i) x|)+∑ x,∑ z,c x z*|b A x-b A z|
    ∃ S T,S⊆T ∧ (∀ A,cut 1 S≤cut 1 A) ∧ ∀ A,cut 0 T≤cut 0 A := by
  intro lev b cut; obtain ⟨A,best,sub,_⟩ := cube_multilevel_cut_nesting (m := 2) y w c hw hc
  exact ⟨A 1,A 0,sub 0 1 (by decide),(best 1).1,(best 0).1⟩
