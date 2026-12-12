/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedRaceCauseReadings
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let z : Fin 3 → ℝ := ![1/4,1/2,3/4]; let a : Fin 3 → ℝ := ![5/8,1/4,5/8]
    let R := fun k : ℕ => (∑ i,a i*(z i)^k)/(∑ i,(z i)^k)
    R 0=1/2 ∧ R 1=1/2 ∧ R 2≠1/2 := by
  intro z a R; have inj : Function.Injective z := by
    intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [z] at e
  have h := (mixed_race_cause_readings 1 (fun _ => 1) z (by simp)
    (fun i => by fin_cases i <;> constructor <;> norm_num [z]) inj).1 a (1/2)
  have e0 : R 0=1/2 := by norm_num [R,z,a,Fin.sum_univ_succ]
  have e1 : R 1=1/2 := by norm_num [R,z,a,Fin.sum_univ_succ]
  refine ⟨e0,e1,fun e => ?_⟩; have all : ∀ k<3,R k=1/2 := by
    intro k hk; interval_cases k <;> assumption
  have bad := (h.mp (by simpa only [one_mul] using all)) 0; norm_num [a] at bad
