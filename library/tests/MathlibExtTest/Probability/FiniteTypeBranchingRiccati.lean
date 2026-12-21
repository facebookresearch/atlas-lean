/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteTypeBranchingRiccati

/-! # Tests for the finite-type branching Riccati equation -/

open Matrix ProbabilityTheory
open WantedExt.Probability.FiniteTypeBranchingRiccatiWanted

namespace MathlibExtTest.Probability.FiniteTypeBranchingRiccati

private def rates : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 2, -2]

private lemma rates_isRateMatrix : IsRateMatrix rates := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [rates]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two, rates]

-- The first coordinate starts at zero and receives mass from the second.
example :
    ∃ u : ℝ → Fin 2 → ℝ,
      ContDiffOn ℝ 1 u (Set.Ici 0) ∧ u 0 = ![0, 1] ∧
      HasDerivWithinAt u ![1, -3] (Set.Ici 0) 0 ∧
      (∀ v : ℝ → Fin 2 → ℝ,
        ContDiffOn ℝ 1 v (Set.Ici 0) → v 0 = ![0, 1] →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt v (rates *ᵥ v t - (v t ^ 2)) (Set.Ici 0) t) →
        Set.EqOn v u (Set.Ici 0)) ∧
      ∀ t ∈ Set.Ici 0, ∀ i,
        0 ≤ u t i ∧ u t i ≤ ctmcTransition rates t i 1 ∧ ctmcTransition rates t i 1 ≤ 1 := by
  have hf : ∀ i : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  obtain ⟨u, hreg, hinit, hderiv, huniq, hbounds⟩ :=
    finiteTypeBranchingRiccati_global_solution rates rates_isRateMatrix 2 (by norm_num) ![0, 1] hf
  have hscale : (2 : ℝ) / 2 = 1 := by norm_num
  refine ⟨u, hreg, hinit, ?_, ?_, ?_⟩
  · have h := hderiv 0 (Set.mem_Ici.mpr le_rfl)
    rw [hinit, hscale, one_smul] at h
    convert h using 1
    ext i
    fin_cases i <;> norm_num [rates, mulVec, dotProduct, Fin.sum_univ_two]
  · intro v hv hzero hd
    apply huniq v hv hzero
    simpa only [hscale, one_smul] using hd
  · intro t ht i
    have hnorm : ‖(![0, 1] : Fin 2 → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
      intro j
      fin_cases j <;> norm_num
    obtain ⟨hn, hu, hp⟩ := hbounds t ht i
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_add] at hu hp
    exact ⟨hn, hu, hp.trans hnorm⟩

end MathlibExtTest.Probability.FiniteTypeBranchingRiccati
