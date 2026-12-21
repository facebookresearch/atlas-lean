/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.ExcitedStateLifetime
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Excited-state lifetime tests

Concrete three-channel decays exercise the kinetic conclusions and strict radiative
comparison (`PhyslibExtTest.Chemistry.ExcitedStateLifetime.strictRadiative`), equality
when the only non-radiative rate is zero
(`PhyslibExtTest.Chemistry.ExcitedStateLifetime.zeroNonradiative`), and the kinetic
conclusion with a zero radiative sum, where the comparison is vacuous
(`PhyslibExtTest.Chemistry.ExcitedStateLifetime.zeroRadiative`).
-/

namespace PhyslibExtTest.Chemistry.ExcitedStateLifetime

open WantedExt.Chemistry
open Chemistry.Kinetics

private theorem strictRadiative :
    firstOrderSol 12 6 (1 / 6) = 12 / Real.exp 1 ∧
    halfLife .firstOrder 6 12 = (1 / 6) * Real.log 2 ∧
    Real.log 2 / 6 = (1 / 6) * Real.log 2 ∧
    firstOrderSol 12 6 ((1 / 6) * Real.log 2) = 6 ∧
    (∀ t, 0 ≤ t → firstOrderSol 12 6 t = 6 → t = (1 / 6) * Real.log 2) ∧
    excitedStateLifetime (![2, 1, 3] : Fin 3 → ℝ) <
      radiativeLifetime (![2, 1, 3] : Fin 3 → ℝ) {0, 2} := by
  let k : Fin 3 → ℝ := ![2, 1, 3]
  have hK : (∑ i, k i) = 6 := by norm_num [k, Fin.sum_univ_three]
  have h := excitedStateLifetime_firstOrder k
    (by intro i; fin_cases i <;> norm_num [k]) (by rw [hK]; norm_num)
    12 (by norm_num) (firstOrderSol 12 6)
    (by intro t _; rw [hK]; exact hasDerivAt_firstOrderSol 12 6 t)
    (firstOrderSol_zero 12 6) {0, 2}
  have hr := h.2.2.2.2.2 (by norm_num [k])
  have hne : excitedStateLifetime k ≠ radiativeLifetime k {0, 2} := by
    intro heq
    have hz := hr.2.mp heq 1 (by decide)
    norm_num [k] at hz
  have hτ : excitedStateLifetime k = 1 / 6 := by
    apply mul_right_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    calc
      excitedStateLifetime k * Real.log 2 = Real.log 2 / 6 := by
        simpa only [hK] using h.2.2.1.symm
      _ = (1 / 6) * Real.log 2 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, lt_of_le_of_ne hr.1 hne⟩
  · simpa [hτ, hK] using h.1
  · simpa [hτ, hK] using h.2.1
  · simpa [hτ, hK] using h.2.2.1
  · simpa [hτ, hK, show (12 : ℝ) / 2 = 6 by norm_num] using h.2.2.2.1
  · simpa [hτ, hK, show (12 : ℝ) / 2 = 6 by norm_num] using h.2.2.2.2.1

private theorem zeroNonradiative :
    excitedStateLifetime (![2, 0, 3] : Fin 3 → ℝ) =
      radiativeLifetime (![2, 0, 3] : Fin 3 → ℝ) {0, 2} := by
  let k : Fin 3 → ℝ := ![2, 0, 3]
  have h := excitedStateLifetime_firstOrder k
    (by intro i; fin_cases i <;> norm_num [k])
    (by norm_num [k, Fin.sum_univ_three]) 12 (by norm_num)
    (firstOrderSol 12 (∑ i, k i))
    (fun t _ => hasDerivAt_firstOrderSol 12 (∑ i, k i) t)
    (firstOrderSol_zero 12 (∑ i, k i)) {0, 2}
  exact (h.2.2.2.2.2 (by norm_num [k])).2.mpr
    (by intro i hi; fin_cases i <;> simp_all [k])

private theorem zeroRadiative :
    firstOrderSol 12 5
      (excitedStateLifetime (![0, 2, 3] : Fin 3 → ℝ)) = 12 / Real.exp 1 ∧
    (∑ i ∈ ({0} : Finset (Fin 3)), (![0, 2, 3] : Fin 3 → ℝ) i) = 0 ∧
    ¬ (0 < ∑ i ∈ ({0} : Finset (Fin 3)), (![0, 2, 3] : Fin 3 → ℝ) i) := by
  let k : Fin 3 → ℝ := ![0, 2, 3]
  have hK : (∑ i, k i) = 5 := by norm_num [k, Fin.sum_univ_three]
  have h := excitedStateLifetime_firstOrder k
    (by intro i; fin_cases i <;> norm_num [k]) (by rw [hK]; norm_num)
    12 (by norm_num) (firstOrderSol 12 5)
    (by intro t _; rw [hK]; exact hasDerivAt_firstOrderSol 12 5 t)
    (firstOrderSol_zero 12 5) {0}
  exact ⟨h.1, by norm_num, by norm_num⟩

end PhyslibExtTest.Chemistry.ExcitedStateLifetime
