/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.StatisticalMechanics.MicrocanonicalShellEntropy

open MeasureTheory Filter WantedExt.StatisticalMechanics
open MathlibExt.Probability.LargeDeviationPrinciple
open scoped ENNReal

namespace PhyslibExtTest.StatisticalMechanics.MicrocanonicalShellEntropy

-- A valid shell has full mass under the returned measure even for a non-probability prior.
example (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n))
    [∀ n, SigmaFinite (ν n)] (V : ℕ → ℝ) (hV : ∀ n, 0 < V n)
    (hVlim : Tendsto V atTop atTop) (H : ∀ n, Ω n → ℝ) (hH : ∀ n, Measurable (H n))
    (n : ℕ) (u δ : ℝ) (hδ : 0 < δ) :
    let S := {ω | |H n ω / V n - u| ≤ δ}
    ∀ (hpos : 0 < ν n S) (hfin : ν n S < ∞),
      (microcanonicalShellEntropy Ω ν V hV hVlim H hH).1.1 n u δ hδ hpos hfin S = 1 := by
  intro S hpos hfin
  rw [(microcanonicalShellEntropy Ω ν V hV hVlim H hH).2.1 n u δ hδ hpos hfin]
  exact ProbabilityTheory.cond_apply_self hpos.ne' hfin.ne

-- With zero Hamiltonians all energy laws are concentrated at zero. The entropy exists,
-- takes value zero there, and takes value minus infinity at any other energy.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let V : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)
    let result := microcanonicalShellEntropy (fun _ => ℝ) (fun _ => ν) V
      (fun n => Nat.cast_pos.mpr (Nat.succ_pos n))
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      (fun _ _ => 0) (fun _ => measurable_const)
    result.1.2.2.2 = some (fun u => -(diracRate (0 : ℝ) u : EReal)) ∧
      result.1.2.1 0 = 0 ∧ ∀ u ≠ 0, result.1.2.2.1 u = ⊥ := by
  intro V result
  have hldp : SatisfiesLDPAtSpeed V (fun n => ν.map (fun _ => 0 / V n)) (diracRate (0 : ℝ)) := by
    simp only [zero_div, Measure.map_const, measure_univ, one_smul]
    have hd := (satisfiesLDPAtSpeed_natCast_iff _ _).mpr (satisfiesLDP_dirac (0 : ℝ))
    refine ⟨hd.tendsto_speed.comp (tendsto_add_atTop_nat 1), hd.isRateFunction, ?_, ?_⟩
    · intro U hU
      have h := hd.lower_bound U hU
      rw [← liminf_nat_add _ 1] at h
      exact h
    · intro F hF
      have h := hd.upper_bound F hF
      rw [← limsup_nat_add _ 1] at h
      exact h
  have hsome := result.2.2.2.2.2 (fun _ => inferInstance) _ hldp
  have hvalues := (result.2.2.2.2.1 _).mp hsome
  refine ⟨hsome, ?_, fun u hu => ?_⟩
  · simpa [diracRate_apply_self] using (hvalues 0).2
  · simpa [diracRate_apply_of_ne hu] using (hvalues u).1

end PhyslibExtTest.StatisticalMechanics.MicrocanonicalShellEntropy
