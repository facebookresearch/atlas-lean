/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.GenealogicalDivergenceIndex

/-!
# Tests for genealogical divergence index bounds

This module exercises `gdi_coalescent_spec` on concrete non-degenerate instances:
general bounds on an exponential law event, and the no-migration value on the
product model at positive split time and population size parameter.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open WantedExt.Biology.GenealogicalDivergenceIndexWanted

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.GenealogicalDivergenceIndex

private theorem general_bounds_nontrivial :
    (expMeasure 1).real (Set.Iic (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∧
    gdi ((expMeasure 1).real (Set.Iic (1 : ℝ))) ∈ Set.Icc (-(1 / 2 : ℝ)) 1 ∧
    0 < (expMeasure 1).real (Set.Iic (1 : ℝ)) ∧
    (expMeasure 1).real (Set.Iic (1 : ℝ)) < 1 := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have h_bounds := (gdi_coalescent_spec (expMeasure 1)).1 (Set.Iic 1) measurableSet_Iic
  have h_val : (expMeasure (1 : ℝ)).real (Set.Iic (1 : ℝ)) = 1 - Real.exp (-1) := by
    have h01 : (0 : ℝ) ≤ 1 := by norm_num
    have h1 : cdf (expMeasure (1 : ℝ)) 1 = (expMeasure (1 : ℝ)).real (Set.Iic 1) :=
      cdf_eq_real _ _
    have h2 : cdf (expMeasure (1 : ℝ)) 1
        = if (0 : ℝ) ≤ 1 then 1 - Real.exp (-((1 : ℝ) * 1)) else 0 :=
      cdf_expMeasure_eq (by norm_num) 1
    simp only [h01, ↓reduceIte] at h2
    have h3 : (-((1 : ℝ) * 1) : ℝ) = -1 := by norm_num
    rw [h3] at h2
    rw [← h1, h2]
  have h_exp_pos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos _
  have h_exp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h_lt1 : (expMeasure (1 : ℝ)).real (Set.Iic (1 : ℝ)) < 1 := by
    rw [h_val]
    linarith
  have h_gt0 : (0 : ℝ) < (expMeasure (1 : ℝ)).real (Set.Iic (1 : ℝ)) := by
    rw [h_val]
    linarith
  exact ⟨h_bounds.1, h_bounds.2, h_gt0, h_lt1⟩

private theorem nomigration_value_nontrivial :
    ((expMeasure (1 : ℝ)).prod (uniformOn (Set.univ : Set (LineagePair 3)))).real
        {ω : ℝ × LineagePair 3 | (1 : ℝ) ≤ Prod.fst ω} = Real.exp (-1) ∧
    ((expMeasure (1 : ℝ)).prod (uniformOn (Set.univ : Set (LineagePair 3)))).real
        {ω : ℝ × LineagePair 3 | Prod.fst ω = (1 : ℝ)} = 0 ∧
    ((expMeasure (1 : ℝ)).prod (uniformOn (Set.univ : Set (LineagePair 3)))).real
        (noMigrationTopology Prod.fst Prod.snd 1)
      = 1 - (2 / 3 : ℝ) * Real.exp (-1) ∧
    gdi (((expMeasure (1 : ℝ)).prod (uniformOn (Set.univ : Set (LineagePair 3)))).real
        (noMigrationTopology Prod.fst Prod.snd 1)) = 1 - Real.exp (-1) ∧
    (1 / 3 : ℝ) < ((expMeasure (1 : ℝ)).prod
        (uniformOn (Set.univ : Set (LineagePair 3)))).real
        (noMigrationTopology Prod.fst Prod.snd 1) ∧
    ((expMeasure (1 : ℝ)).prod (uniformOn (Set.univ : Set (LineagePair 3)))).real
        (noMigrationTopology Prod.fst Prod.snd 1) < 1 := by
  have hE : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hne : Nonempty (LineagePair 3) := ⟨pairA⟩
  have hτAB : (0 : ℝ) ≤ 1 := by norm_num
  have hθA : (0 : ℝ) < 2 := by norm_num
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  have hTimeLaw : HasLaw Prod.fst (expMeasure (2 / (2 : ℝ)))
      ((expMeasure (1 : ℝ)).prod (uniformOn (Set.univ : Set (LineagePair 3)))) := by
    rw [h22]
    exact measurePreserving_fst.hasLaw
  have hPairLaw : HasLaw Prod.snd (uniformOn (Set.univ : Set (LineagePair 3)))
      ((expMeasure (1 : ℝ)).prod (uniformOn (Set.univ : Set (LineagePair 3)))) :=
    measurePreserving_snd.hasLaw
  have hIndependent : IndepFun Prod.fst Prod.snd
      ((expMeasure (1 : ℝ)).prod (uniformOn (Set.univ : Set (LineagePair 3)))) :=
    indepFun_prod measurable_id measurable_id
  have h := (gdi_coalescent_spec _).2 1 2 hτAB hθA Prod.fst Prod.snd
    measurable_fst measurable_snd hTimeLaw hPairLaw hIndependent
  obtain ⟨h_surv, h_sing, h_P1, h_gdi, _, _⟩ := h
  have h_arg : (-2 : ℝ) * 1 / 2 = -1 := by norm_num
  rw [h_arg] at h_surv h_P1 h_gdi
  have h_exp_pos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos _
  have h_exp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h_P1_lt : ((expMeasure (1 : ℝ)).prod
      (uniformOn (Set.univ : Set (LineagePair 3)))).real
      (noMigrationTopology Prod.fst Prod.snd 1) < 1 := by
    rw [h_P1]
    linarith
  have h_P1_gt : (1 / 3 : ℝ) < ((expMeasure (1 : ℝ)).prod
      (uniformOn (Set.univ : Set (LineagePair 3)))).real
      (noMigrationTopology Prod.fst Prod.snd 1) := by
    rw [h_P1]
    linarith
  exact ⟨h_surv, h_sing, h_P1, h_gdi, h_P1_gt, h_P1_lt⟩

end DomainsTest.Biology.PopulationGenetics.Coalescent.GenealogicalDivergenceIndex
