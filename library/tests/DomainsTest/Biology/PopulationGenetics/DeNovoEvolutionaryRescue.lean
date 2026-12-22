/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.DeNovoEvolutionaryRescue

/-! # Checks for evolutionary rescue from de novo mutations -/

namespace DomainsTest.Biology.PopulationGenetics.DeNovoEvolutionaryRescue

open MeasureTheory Set WantedExt.Biology.DeNovoEvolutionaryRescueWanted
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

example {C : ℝ≥0 → Ω → ℕ} (hC : IsRescueProcess P C 6 2 5 (1 / 2) (3 / 4)) :
    rescueProbability P C =
      1 - Real.exp (-(∫ t in Ioi (0 : ℝ), successfulLineageIntensity 6 2 5 (1 / 2) (3 / 4) t)) ∧
    (∫ t in Ioi (0 : ℝ), successfulLineageIntensity 6 2 5 (1 / 2) (3 / 4) t) = 3 / 2 ∧
    rescueProbability P C = 1 - Real.exp (-(3 / 2)) := by
  obtain ⟨hIntegral, hMean, hClosed, _⟩ :=
    de_novo_evolutionary_rescue P C 6 2 5 (1 / 2) (3 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) hC
  refine ⟨hIntegral, ?_, ?_⟩
  · convert hMean using 1
    norm_num
  · convert hClosed using 1
    norm_num

example {C₁ C₂ : ℝ≥0 → Ω → ℕ} (hC₁ : IsRescueProcess P C₁ 6 2 5 (1 / 4) (1 / 2))
    (hC₂ : IsRescueProcess P C₂ 6 2 5 (1 / 2) (1 / 2)) :
    rescueProbability P C₂ > rescueProbability P C₁ ∧
      ¬ rescueProbability P C₁ > rescueProbability P C₂ := by
  have hCompare := (de_novo_evolutionary_rescue P C₂ 6 2 5 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [mem_Icc])
    (by norm_num [mem_Icc]) hC₂).2.2.2
  have hSmall : IsRescueProcess P C₁ 6 2 5 ((1 / 4 : ℝ) * (1 : ℕ)) (1 / 2) := by
    simpa using hC₁
  have hLarge : IsRescueProcess P C₂ 6 2 5 ((1 / 4 : ℝ) * (2 : ℕ)) (1 / 2) := by
    convert hC₂ using 1
    norm_num
  constructor
  · apply (hCompare (1 / 4) (fun _ => 1 / 2) 2 1 C₂ C₁ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [mem_Icc])
      (by norm_num [mem_Icc]) hLarge hSmall).2
    norm_num
  · intro h
    have hCopies := (hCompare (1 / 4) (fun _ => 1 / 2) 1 2 C₁ C₂ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [mem_Icc])
      (by norm_num [mem_Icc]) hSmall hLarge).1 h
    norm_num at hCopies

end DomainsTest.Biology.PopulationGenetics.DeNovoEvolutionaryRescue
