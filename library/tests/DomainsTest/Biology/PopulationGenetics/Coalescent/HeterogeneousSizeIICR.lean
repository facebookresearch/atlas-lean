/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Coalescent.HeterogeneousSizeIICR
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of heterogeneous-size IICR

Two classes have proportions one third and two thirds and sizes one and two. The tests
check the probability law, survival, density, IICR, strict increase, harmonic mean and limit.
They also check that negative times give an undefined IICR.
-/

namespace DomainsTest.Biology.HeterogeneousSizeIICR

open MeasureTheory Set
open scoped ENNReal Topology
open Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
open WantedExt.Biology.InverseInstantaneousCoalescenceRateWanted
open WantedExt.Biology.HeterogeneousSizeIICRWanted

private noncomputable def weights (i : Fin 2) : ℝ := if i = 0 then 1 / 3 else 2 / 3
private noncomputable def sizes (i : Fin 2) : ℝ := if i = 0 then 1 else 2
private noncomputable def law (i : Fin 2) : Measure ℝ :=
  ProbabilityTheory.expMeasure (sizes i)⁻¹
private lemma weights_pos (i : Fin 2) : 0 < weights i := by
  fin_cases i <;> norm_num [weights]
private lemma sizes_pos (i : Fin 2) : 0 < sizes i := by
  fin_cases i <;> norm_num [sizes]
private instance law_probability (i : Fin 2) : IsProbabilityMeasure (law i) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (sizes_pos i))
private lemma law_pairTime (i : Fin 2) : IsPairTimeLaw (fun _ => sizes i) (law i) := by
  constructor
  · intro t _
    exact intervalIntegrable_const
  · intro t ht
    let : IsProbabilityMeasure (ProbabilityTheory.expMeasure (sizes i)⁻¹) := law_probability i
    have hcdf := ProbabilityTheory.cdf_expMeasure_eq (inv_pos.mpr (sizes_pos i)) t
    rw [ProbabilityTheory.cdf_eq_real] at hcdf
    change (law i).real (Iic t) = if 0 ≤ t then
      1 - Real.exp (-((sizes i)⁻¹ * t)) else 0 at hcdf
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hcdf]
    simp [ht, MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS.cumRate,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
private lemma weights_sum : ∑ i, weights i = 1 := by
  norm_num [Fin.sum_univ_two, weights]
private lemma distinct_sizes : ∃ i j, sizes i ≠ sizes j := by
  refine ⟨0, 1, ?_⟩
  norm_num [sizes]
private lemma largest_size : (Finset.univ.image sizes).max'
    (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr
      (inferInstance : Nonempty (Fin 2)))) = 2 := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> norm_num [sizes]
  · simpa [sizes] using (Finset.le_max' (Finset.univ.image sizes) (sizes 1)
      (Finset.mem_image_of_mem sizes (Finset.mem_univ (1 : Fin 2))))

example : IsProbabilityMeasure (mixLaw 2 weights law) :=
  (iicr_heterogeneous_size 2 inferInstance weights sizes weights_pos weights_sum
    sizes_pos law law_pairTime).1

example (t : ℝ) (ht : 0 ≤ t) : survival (mixLaw 2 weights law) t =
    ENNReal.ofReal ((1 / 3) * Real.exp (-t) + (2 / 3) * Real.exp (-(1 / 2) * t)) := by
  simpa [mixTail, Fin.sum_univ_two, weights, sizes] using
    (iicr_heterogeneous_size 2 inferInstance weights sizes weights_pos weights_sum
      sizes_pos law law_pairTime).2.1 t ht

example : volume.withDensity (mixDensity 2 weights sizes) = mixLaw 2 weights law :=
  (iicr_heterogeneous_size 2 inferInstance weights sizes weights_pos weights_sum
    sizes_pos law law_pairTime).2.2.1

example (t : ℝ) (ht : 0 ≤ t) : iicr (mixLaw 2 weights law) (mixDensity 2 weights sizes) t =
    some (ENNReal.ofReal (mixTail 2 weights sizes t) /
      ENNReal.ofReal (mixDens 2 weights sizes t)) :=
  (iicr_heterogeneous_size 2 inferInstance weights sizes weights_pos weights_sum
    sizes_pos law law_pairTime).2.2.2.1 t ht

example (t : ℝ) (ht : t < 0) : iicr (mixLaw 2 weights law) (mixDensity 2 weights sizes) t =
    none := by
  simp [iicr, not_le.mpr ht]

example (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
    mixTail 2 weights sizes s / mixDens 2 weights sizes s <
      mixTail 2 weights sizes t / mixDens 2 weights sizes t :=
  ((iicr_heterogeneous_size 2 inferInstance weights sizes weights_pos weights_sum
    sizes_pos law law_pairTime).2.2.2.2 distinct_sizes).1 hs (hs.trans hst.le) hst

example : mixTail 2 weights sizes 0 / mixDens 2 weights sizes 0 = 3 / 2 := by
  have h := ((iicr_heterogeneous_size 2 inferInstance weights sizes weights_pos weights_sum
    sizes_pos law law_pairTime).2.2.2.2 distinct_sizes).2.1
  calc
    _ = (∑ i, weights i / sizes i)⁻¹ := h
    _ = 3 / 2 := by norm_num [Fin.sum_univ_two, weights, sizes]

example : Filter.Tendsto (fun t => mixTail 2 weights sizes t / mixDens 2 weights sizes t)
    Filter.atTop (𝓝 2) := by
  simpa only [largest_size] using
    ((iicr_heterogeneous_size 2 inferInstance weights sizes weights_pos weights_sum
      sizes_pos law law_pairTime).2.2.2.2 distinct_sizes).2.2

end DomainsTest.Biology.HeterogeneousSizeIICR
