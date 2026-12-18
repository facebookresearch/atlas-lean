/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianRealizedVariance
import MathlibExt.Probability.Distributions.GaussianTail
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-! # Two-increment residual, endpoint selection and joint fluctuations -/

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace MathlibExtTest.Probability.BrownianRealizedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

-- With two increments the residual is the squared contrast between the two halves.
example (hB : IsBrownianReal B P) :
    let D (ω : Ω) := (2 * B (1 / 2) ω - B 1 ω) ^ 2
    HasLaw D (chiSquareMeasure 1) P ∧ IndepFun (B 1) D P := by
  intro D
  obtain ⟨hl, hi⟩ := hB.realizedVariance_endpoint (n := 2) (by decide)
  have he : (fun ω ↦ (2 : ℝ) * unitRealizedVariance B 2 ω - (B 1 ω) ^ 2) =ᵐ[P] D := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    dsimp only [D, unitRealizedVariance]
    norm_num [Finset.sum_range_succ, h0]; ring
  exact ⟨hl.congr he.symm, hi.congr .rfl he⟩

-- Select paths that end positive, an event of mass exactly one half.
example (hB : IsBrownianReal B P) :
    let A := {ω | 0 < B 1 ω}
    have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
    ∃ h : P A = 1 / 2,
      have : IsProbabilityMeasure P[|A] := cond_isProbabilityMeasure (by rw [h]; norm_num)
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (unitRealizedVariance B n ω - 1))
        atTop id (fun _ ↦ P[|A]) (gaussianReal 0 2) := by
  intro A _
  have hA : P A = 1 / 2 := ((hB.hasLaw_eval 1).measure_eq (p := fun x ↦ 0 < x)
    measurableSet_Ioi).trans (gaussianReal_Ioi_zero one_ne_zero)
  exact ⟨hA, hB.realizedVariance_conditional_clt (S := Ioi 0) measurableSet_Ioi
    (show P A ≠ 0 by rw [hA]; norm_num)⟩

-- Adding the endpoint to the normalized error gives variance three, not variance two.
example (hB : IsBrownianReal B P) :
    have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
    TendstoInDistribution (fun (n : ℕ) ω ↦ B 1 ω + √(n : ℝ) * (unitRealizedVariance B n ω - 1))
      atTop id (fun _ ↦ P) (gaussianReal 0 3) := by
  intro _
  let μ := (gaussianReal 0 1).prod (gaussianReal 0 2)
  have hi : IndepFun Prod.fst Prod.snd μ := indepFun_prod measurable_id measurable_id
  have hm : μ.map (fun z : ℝ × ℝ ↦ z.1 + z.2) = gaussianReal 0 3 := by
    have hs := gaussianReal_add_gaussianReal_of_indepFun hi
      (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 2)).hasLaw
      (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 2)).hasLaw
    norm_num at hs; exact hs
  have h := hB.realizedVariance_joint_clt.continuous_comp
    (continuous_fst.add continuous_snd : Continuous (fun z : ℝ × ℝ ↦ z.1 + z.2))
  refine ⟨h.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hh := h.tendsto
  have he : ((gaussianReal 0 1).prod (gaussianReal 0 2)).map
      ((Prod.fst : ℝ × ℝ → ℝ) + Prod.snd) = gaussianReal 0 3 := hm
  simp only [Function.comp_id, he] at hh
  simpa only [Measure.map_id, Function.comp_def, Pi.add_apply] using hh

end MathlibExtTest.Probability.BrownianRealizedVariance
