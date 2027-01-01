/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DeletedMomentSignShell
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let x := (![1,-1,1/3,-1/3] : Fin 4 → ℝ); let y := (![-1,1,1/3,-1/3] : Fin 4 → ℝ)
    let D := fun (v : Fin 4 → ℝ) i (p : ℕ) => ∑ j∈univ.erase i,(v j+v i/3)^p
    (∀ i,D x i 2=D y i 2 ∧ D x i 3=D y i 3) ∧ x≠y ∧ (fun i => -x i)≠y := by
  intro x y D; refine ⟨?_,?_,?_⟩
  · have e := deleted_moment_sign_shell (I := Fin 4) (by decide) x y
      (by norm_num [x,Fin.sum_univ_succ]) (by norm_num [y,Fin.sum_univ_succ])
    have h := e.mpr (by intro i; fin_cases i <;> norm_num [x,y,Fin.sum_univ_succ])
    intro i; convert h i using 3 <;> norm_num [D]
  · intro e; have z := congrFun e 0; norm_num [x,y] at z
  · intro e; have z := congrFun e 2; norm_num [x,y] at z
