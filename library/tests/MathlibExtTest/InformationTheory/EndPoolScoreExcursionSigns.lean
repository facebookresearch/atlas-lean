/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EndPoolScoreExcursionSigns
import Mathlib.Tactic

open InformationTheory

-- Two independent sign excursions have the same losses at every end cut despite not being
-- global negatives of one another.
private def f (i : ℕ) : ℝ := ([1,-1,2,-2] : List ℝ).getD i 0
private def g (i : ℕ) : ℝ := ([1,-1,-2,2] : List ℝ).getD i 0

example :
    let S := fun h k => ∑ i ∈ Finset.range k,(h i : ℝ)
    let E := fun h k => ∑ i ∈ Finset.range k,(h i : ℝ)^2
    ∀ k≤4, E f k-(S f k)^2/k=E g k-(S g k)^2/k ∧
      E f 4-E f k-(S f 4-S f k)^2/(4-(k:ℝ))=E g 4-E g k-(S g 4-S g k)^2/(4-(k:ℝ)) := by
  have h := end_pool_score_excursion_signs 4 (fun _ => 1) f g (fun _ => by norm_num)
    (by norm_num [Finset.sum_range_succ,f,List.getD])
    (by norm_num [Finset.sum_range_succ,g,List.getD])
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,one_mul] at h
  exact h.mpr (by
    refine ⟨fun k => if k≤2 then 1 else -1,fun k => by dsimp only; split_ifs <;> simp,?_,?_⟩
    · intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ,f,g,List.getD]
    · intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ,f,List.getD])
