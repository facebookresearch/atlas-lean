/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MoranBetaApproximation
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FinCases

/-!
# Tests for the two-allele Moran stationary law
-/

namespace DomainsTest.Biology.PopulationGenetics.MoranBetaApproximation

open MeasureTheory ProbabilityTheory WantedExt.Biology.MoranBetaApproximationWanted

private noncomputable abbrev uniformLaw := uniformOn (Set.univ : Set (Fin 3))

private lemma uniform_stationary : moranStationary 1 (1 / 4) (1 / 4) uniformLaw := by
  have hm (i : Fin 3) : uniformLaw.real {i} = 1 / 3 := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.toReal_div, ENNReal.toReal_natCast]
    norm_num
  intro j
  simp_rw [hm]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, moranStep, moranDown, moranUp]

-- Symmetric mutation at u = v = 1/4 makes the three counts equiprobable for n = 1.
example :
    (∫ i, (i : ℝ) / 2 ∂uniformLaw) = 1 / 2 ∧
    variance (fun i : Fin 3 => (i : ℝ) / 2) uniformLaw = 1 / 6 ∧
    smoothDist2 (lawW 1 uniformLaw) (betaMeasure (1 / 2) (1 / 2)) ∈
      Set.Icc (1 / 64) (moranBetaConst (1 / 2) (1 / 2)) := by
  have h := moran_beta_approximation_rate 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) uniformLaw (by convert uniform_stationary using 1 <;> norm_num)
  obtain ⟨hm, hv, hu, hl⟩ := h
  exact ⟨by convert hm using 1 <;> norm_num, by convert hv using 1 <;> norm_num,
    by convert hl using 1; norm_num, by convert hu using 1; norm_num⟩

-- Unequal mutation probabilities distinguish the direction of the stationary bias.
example (π : Measure (Fin 5)) [IsProbabilityMeasure π] (hs : moranStationary 2 (1 / 2) (1 / 4) π) :
    (∫ i, (i : ℝ) / 4 ∂π) = 1 / 3 ∧
    variance (fun i : Fin 5 => (i : ℝ) / 4) π = 8 / 117 := by
  have h := moran_beta_approximation_rate 2 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) π (by convert hs using 1 <;> norm_num)
  exact ⟨by convert h.1 using 1 <;> norm_num, by convert h.2.1 using 1 <;> norm_num⟩

end DomainsTest.Biology.PopulationGenetics.MoranBetaApproximation
