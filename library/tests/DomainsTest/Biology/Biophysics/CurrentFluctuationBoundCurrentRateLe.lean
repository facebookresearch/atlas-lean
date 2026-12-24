/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CurrentFluctuationBoundCurrentRateLe
import Mathlib.Tactic.FinCases

/-!
# Current fluctuations on a biased three-state cycle

A cycle with clockwise rate two, reverse rate one, and uniform stationary density satisfies
the setting with both signs of stationary edge current. The bound for a multiple of that current
reduces to an explicit cost; doubled and reversed currents give positive-cost tests. A
non-conservative current is checked to have infinite rate.

Sources: T. R. Gingrich, J. M. Horowitz, N. Perunov and J. L. England, "Dissipation bounds all
steady-state current fluctuations", Phys. Rev. Lett. 116 (2016) 120601, Eq. (3)
(arXiv:1512.02212).
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.CurrentFluctuationBoundCurrentRateLe

open WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

private def rates (y z : Fin 3) : ℝ :=
  if y = z then 0 else if z = y + 1 then 2 else 1

private noncomputable def density (_ : Fin 3) : ℝ := 1 / 3

private noncomputable def current (k : ℝ) (y z : Fin 3) : ℝ := k * meanCurrent rates density y z

private lemma cycle_setting : Setting rates density := by
  constructor
  · intro y z
    fin_cases y <;> fin_cases z <;> norm_num [rates]
  · intro y z
    fin_cases y <;> fin_cases z <;> norm_num [rates]
  · intro y z
    by_cases hyz : y = z
    · subst z
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      simp only [rates, hyz, ite_eq_right, not_false_eq_true]
      split_ifs <;> norm_num
  · intro y
    norm_num [density]
  · norm_num [density, Fin.sum_univ_three]
  · intro z
    fin_cases z <;> norm_num [density, rates, Fin.sum_univ_three]
  · rintro ⟨y, z⟩ he
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    fin_cases y <;> fin_cases z <;> norm_num [rates, density, meanCurrent] at *

private lemma current_conservative (k : ℝ) : Conservative rates (current k) := by
  constructor
  · intro y z
    unfold current meanCurrent
    ring
  constructor
  · intro y z
    fin_cases y <;> fin_cases z <;> norm_num [rates, current, density, meanCurrent]
  · intro y
    fin_cases y <;> simp [current, meanCurrent, rates, density, Fin.sum_univ_three] <;> ring

private lemma cycle_edges : edges rates = {(0, 1), (0, 2), (1, 2)} := by
  ext ⟨y, z⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases y <;> fin_cases z <;> norm_num [rates]

/-- The bound for every multiple of the stationary current of the biased three-state cycle. -/
public theorem current_multiple_bound (k : ℝ) :
    let r : Fin 3 → Fin 3 → ℝ := fun y z =>
      if y = z then 0 else if z = y + 1 then 2 else 1
    currentRate r (fun y z => k * ((1 / 3 : ℝ) * r y z - (1 / 3 : ℝ) * r z y)) ≤
      ENNReal.ofReal ((k - 1) ^ 2 * Real.log 2 / 4) := by
  change currentRate rates (current k) ≤ ENNReal.ofReal ((k - 1) ^ 2 * Real.log 2 / 4)
  have hcost : (∑ e ∈ edges rates, (current k e.1 e.2 - meanCurrent rates density e.1 e.2) ^ 2 *
      (meanCurrent rates density e.1 e.2 * force rates density e.1 e.2) /
        (4 * meanCurrent rates density e.1 e.2 ^ 2)) = (k - 1) ^ 2 * Real.log 2 / 4 := by
    rw [cycle_edges]
    norm_num [current, meanCurrent, force, rates, density]
    rw [one_div (2 : ℝ), Real.log_inv]
    ring
  simpa only [hcost] using currentRate_le rates density cycle_setting (current k)
    (current_conservative k)

example : currentRate rates (current 2) ≤ ENNReal.ofReal (Real.log 2 / 4) := by
  have hsq : ((2 : ℝ) - 1) ^ 2 = 1 := by norm_num
  have h := current_multiple_bound 2
  change currentRate rates (current 2) ≤ ENNReal.ofReal (((2 : ℝ) - 1) ^ 2 * Real.log 2 / 4) at h
  simpa only [hsq, one_mul] using h

example : currentRate rates (current (-1)) ≤ ENNReal.ofReal (Real.log 2) := by
  have hsq : ((-1 : ℝ) - 1) ^ 2 = 4 := by norm_num
  have h := current_multiple_bound (-1)
  change currentRate rates (current (-1)) ≤
    ENNReal.ofReal (((-1 : ℝ) - 1) ^ 2 * Real.log 2 / 4) at h
  simpa only [hsq, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using h

example : currentRate rates (fun _ _ => (1 : ℝ)) = ⊤ := by
  classical
  have hnc : ¬Conservative rates (fun _ _ => (1 : ℝ)) := by
    intro h
    have hdiag := h.1 0 0
    norm_num at hdiag
  rw [currentRate, ite_eq_right hnc]

-- Clockwise the current is 1/3 and the force is log 2.
example : (1 / 3 : ℝ) * Real.log 2 =
    2 * (1 / 3) * Real.arsinh ((1 / 3) / (2 * Real.sqrt (2 / 9))) := by
  convert meanCurrent_mul_force rates density cycle_setting 0 1 (by norm_num [rates]) using 1 <;>
    norm_num [meanCurrent, force, traffic, rates, density]

-- Reversing the edge negates the current and force but keeps the same entropy production.
example : (1 / 3 : ℝ) * Real.log 2 =
    2 * (-1 / 3) * Real.arsinh ((-1 / 3) / (2 * Real.sqrt (2 / 9))) := by
  convert meanCurrent_mul_force rates density cycle_setting 1 0 (by norm_num [rates]) using 1 <;>
    norm_num [meanCurrent, force, traffic, rates, density, Real.log_div]

end DomainsTest.Biology.Biophysics.CurrentFluctuationBoundCurrentRateLe
