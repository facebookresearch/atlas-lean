/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.LowestExposureVaccination
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Limits and coverage checks for lowest-exposure-first vaccination
-/

open WantedExt.Biology.LowestExposureVaccinationWanted Filter
open scoped Topology

private lemma decay {f r : ℝ → ℝ} (hr : Tendsto r atTop atTop)
    (h : ∃ c : ℝ, 0 < c ∧ Asymptotics.IsBigO atTop f (fun b => Real.exp (-(c * r b)))) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨c, hc, he⟩ := h
  exact he.trans_tendsto (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hr.const_mul_atTop hc)))

private lemma ratio_limit {f : ℝ → ℝ}
    (h : ∃ c : ℝ, 0 < c ∧ Asymptotics.IsBigO atTop (fun b => f b - 1)
      (fun b => Real.exp (-(c * b)))) :
    Tendsto f atTop (𝓝 1) := by
  simpa using (decay (r := id) tendsto_id h).add_const 1

-- The three relative errors vanish even when the optimal allocation changes with transmission.
example
    (n : ℕ) (P : Params n) (hP : P.Valid) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1)
    (hordered : Monotone P.exposure)
    (z : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hfinal : ∀ β, 0 < β → ∀ a, AdmissibleAllocation P v a →
      IsGreatest {w | IsFinalSize P β a w} (z β a))
    (aOpt : ℝ → Fin (n + 1) → ℝ)
    (hopt_admissible : ∀ β, 0 < β → AdmissibleAllocation P v (aOpt β))
    (hopt : ∀ β, 0 < β → ∀ a, AdmissibleAllocation P v a →
      attackRate (z β (aOpt β)) ≤ attackRate (z β a)) :
    (∑ i, lowestExposureFirst P v i) = v ∧
    Tendsto (fun b => (attackRate (z b (lowestExposureFirst P v)) -
      attackRate (z b (aOpt b))) / (1 - attackRate (z b (aOpt b)))) atTop (𝓝 0) ∧
    (∀ a, AdmissibleAllocation P v a →
      Tendsto (fun b => (1 - attackRate (z b a)) /
        (∑ i, (a i * Real.exp (-(P.leakiness * b / P.recovery * P.exposure i)) +
          (P.population i - a i) * Real.exp (-(b / P.recovery * P.exposure i)))))
        atTop (𝓝 1)) ∧
    (0 < v → Tendsto (fun b => (1 - attackRate (z b (lowestExposureFirst P v))) /
      (∑ i, lowestExposureFirst P v i *
        Real.exp (-(P.leakiness * b / P.recovery * P.exposure i)))) atTop (𝓝 1)) := by
  obtain ⟨hg, hr, hgap, ha, hvac⟩ := lowestExposureFirst_asymptotically_optimal
    n P hP v hv hordered z hfinal aOpt hopt_admissible hopt
  exact ⟨hg.2, decay hr hgap, fun a h => ratio_limit (ha a h),
    fun h => ratio_limit (hvac h)⟩

-- Check clipping and partial filling for two equally exposed groups.
private noncomputable def pair : Params 1 where
  population := fun i => if i = 0 then 1 / 3 else 2 / 3
  contact := fun _ _ => 1
  susceptibility := fun _ => 1
  infectivity := fun _ => 1
  recovery := 1
  leakiness := 1 / 2

example : lowestExposureFirst pair 0 = 0 ∧
    lowestExposureFirst pair (1 / 2) 0 = 1 / 3 ∧
    lowestExposureFirst pair (1 / 2) 1 = 1 / 6 ∧
    lowestExposureFirst pair 1 = pair.population := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    try ext i; fin_cases i
  all_goals norm_num [lowestExposureFirst, pair, Fin.sum_univ_two, min_def, max_def]
