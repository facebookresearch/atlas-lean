/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OppositeGeometricBlur
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (t : ℝ) :
    let f : Fin 2 → ℝ := ![1/3,2/3]; let E := Equiv.swap (0:Fin 2) 1
    (∃ u : Fin 2 → ℝ,t∈Set.Ioo (0:ℝ) 1 ∧ (∀ i,0<u i) ∧ (∑ i,u i)=1 ∧
      (∀ i,f i=(1-t)*u i+t*f (E.symm i)) ∧ (∀ i,f i=(1-t)*u i+t*f (E i))) ↔
        t∈Set.Ioo (0:ℝ) (1/2) := by
  intro f E; let p : Fin 2 → ℝ := ![2/9,7/9]
  have h := (opposite_geometric_blur E f f (by intro i; fin_cases i <;> norm_num [f])
    (by norm_num [f,Fin.sum_univ_succ]) (1/4) p (by
      refine ⟨by constructor <;> norm_num,?_,by norm_num [p,Fin.sum_univ_succ],?_,?_⟩ <;>
        intro i <;> fin_cases i <;> norm_num [p,f,E,Equiv.swap_apply_def])).2.2 rfl
  constructor
  · rintro ⟨u,fit⟩; have v := (h.2 t u).mp fit; have z := v.2.1 0
    norm_num [f,E,Equiv.swap_apply_def] at z; exact ⟨v.1.1,z⟩
  · rintro ⟨lo,hi⟩; refine ⟨_,(h.2 t _).mpr ⟨⟨lo,by linarith only [hi]⟩,?_,rfl⟩⟩
    intro i; fin_cases i <;> norm_num [f,E,Equiv.swap_apply_def] <;> linarith only [hi]
