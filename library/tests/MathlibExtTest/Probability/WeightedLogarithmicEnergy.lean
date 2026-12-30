/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Probability.WeightedLogarithmicEnergy

open MeasureTheory WantedExt.Probability.WeightedLogarithmicEnergy

variable {S : Set ℂ} (hS : IsClosed S) (hcap : HasPositiveLogarithmicCapacity S)

-- A point mass has infinite energy, even if the field is finite at its support.
example (V : S → EReal) (hV : IsAdmissibleExternalField S V) (x : S) :
    (weightedLogarithmicEnergy S hS hcap V hV).val ⟨Measure.dirac x, inferInstance⟩ = ⊤ := by
  have hd : weightedLogarithmicKernel S V x x = ⊤ := by
    simp only [weightedLogarithmicKernel, logarithmicKernel, sub_self, norm_zero,
      ENNReal.ofReal_zero, ENNReal.log_zero, EReal.neg_bot]
    exact EReal.top_add_of_ne_bot ((EReal.mul_ne_bot _ _).mpr
      ⟨.inl (EReal.coe_ne_bot _), .inr (EReal.add_ne_bot_iff.mpr ⟨hV.1 x, hV.1 x⟩),
        .inl (EReal.coe_ne_top _), .inl (by positivity)⟩)
  obtain ⟨_, _, h⟩ := (weightedLogarithmicEnergy S hS hcap V hV).property
  refine (h ⟨Measure.dirac x, inferInstance⟩).1.trans ?_
  change extendedIntegral _ ((Measure.dirac x).prod (Measure.dirac x)) = ⊤
  simp [extendedIntegral, Measure.dirac_prod_dirac, hd]

-- With no external field the functional agrees with the energy of the pushforward.
example (hV : IsAdmissibleExternalField S (fun _ => 0)) (μ : ProbabilityMeasure S) :
    (weightedLogarithmicEnergy S hS hcap (fun _ => 0) hV).val μ =
      logarithmicEnergy ((μ : Measure S).map Subtype.val) := by
  obtain ⟨_, _, h⟩ := (weightedLogarithmicEnergy S hS hcap (fun _ => 0) hV).property
  have hzero : extendedIntegral (fun _ => 0) (μ : Measure S) = 0 := by
    simp [extendedIntegral]
  simpa only [hzero, add_zero] using ((h μ).2.2.2.2 (by simp [hzero])).2
