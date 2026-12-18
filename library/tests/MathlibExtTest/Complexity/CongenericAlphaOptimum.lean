/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CongenericAlphaOptimum
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let u : Fin 3 → ℝ := ![1/4,1/2,3/4]
    let m := fun y : Fin 3 → ℝ => ∑ i,u i*y i
    let V := fun y => (∑ i,(1-u i^2)*y i^2)+(m y)^2
    let a := fun y => ((0:ℕ)+3:ℝ)/((0:ℕ)+3-1:ℝ)*(1-(∑ i,y i^2)/V y)
    let best := fun (F : (Fin 3 → ℝ) → ℝ) y => y≠0 ∧ ∀ z,z≠0 → F z≤F y
    (¬∃ y,best a y ∧ best (fun v => (m v)^2/V v) y) ∧ ¬best a (fun _ => 1) := by
  intro u m V a best
  obtain ⟨k,pk,_,_,opt,_,_,joint⟩ := congeneric_alpha_optimum 0 u (by
    intro i; fin_cases i <;> constructor <;> norm_num [u]) ⟨0,1,by norm_num [u]⟩
  refine ⟨joint,fun h => ?_⟩; obtain ⟨c,_,e⟩ := (opt _).mp h
  have v := e 0; have w := e 1; have z := e 2; norm_num [u] at v w z
  field_simp at v w z; linarith only [v,w,z]
