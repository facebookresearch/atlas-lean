/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.DeviationRegressionModel
import Mathlib.Tactic.NormNum

/-!
# Tests for interaction conditional moments

The examples specialize
`WantedExt.Biology.DeviationRegressionModelWanted.interaction_conditional_moments`
to an interaction coefficient of two and unit partner and noise variances, with all three
genotype groups supported. Centered and noncentered partners give conditional means
`5, 5, 5` and `5, 7, 9`, respectively; both give conditional variances `1, 5, 17`
and a variance QTL.
-/

namespace DomainsTest.Biology.StatisticalGenetics.DeviationRegressionModel

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.DeviationRegressionModelWanted

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X₁ : Ω → Fin 3) (X₂ ε : Ω → ℝ)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hε : Measurable ε)
    (hX₂L2 : MemLp X₂ 2 P) (hεL2 : MemLp ε 2 P)
    (hpair : IndepFun (fun ω => (X₂ ω, ε ω)) X₁ P) (hnoise : IndepFun X₂ ε P)
    (hmean : ∫ ω, X₂ ω ∂P = 0) (hcentered : ∫ ω, ε ω ∂P = 0)
    (hpartnerVariance : variance X₂ P = 1) (hnoiseVariance : variance ε P = 1)
    (hsupport : ∀ x : Fin 3, 0 < P (X₁ ⁻¹' {x})) :
    (∀ x : Fin 3, (∫ ω, interactionPhenotype 5 2 X₁ X₂ ε ω ∂(P[|X₁ ⁻¹' {x}])) = 5) ∧
      variance (interactionPhenotype 5 2 X₁ X₂ ε) (P[|X₁ ⁻¹' {0}]) = 1 ∧
      variance (interactionPhenotype 5 2 X₁ X₂ ε) (P[|X₁ ⁻¹' {1}]) = 5 ∧
      variance (interactionPhenotype 5 2 X₁ X₂ ε) (P[|X₁ ⁻¹' {2}]) = 17 ∧
      IsVarianceQTL P X₁ (interactionPhenotype 5 2 X₁ X₂ ε) := by
  have h := interaction_conditional_moments P X₁ X₂ ε 5 2 0 1 1
    hX₁ hX₂ hε hX₂L2 hεL2 hpair hnoise hmean hcentered hpartnerVariance hnoiseVariance
  refine ⟨fun x => h.2.2 rfl x (hsupport x), ?_, ?_, ?_, ?_⟩
  · convert (h.1 0 (hsupport 0)).2 using 1; norm_num
  · convert (h.1 1 (hsupport 1)).2 using 1; norm_num
  · convert (h.1 2 (hsupport 2)).2 using 1; norm_num
  · exact h.2.1 (by norm_num) (by norm_num) ⟨0, 2, hsupport 0, hsupport 2, by norm_num⟩

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X₁ : Ω → Fin 3) (X₂ ε : Ω → ℝ)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hε : Measurable ε)
    (hX₂L2 : MemLp X₂ 2 P) (hεL2 : MemLp ε 2 P)
    (hpair : IndepFun (fun ω => (X₂ ω, ε ω)) X₁ P) (hnoise : IndepFun X₂ ε P)
    (hmean : ∫ ω, X₂ ω ∂P = 1) (hcentered : ∫ ω, ε ω ∂P = 0)
    (hpartnerVariance : variance X₂ P = 1) (hnoiseVariance : variance ε P = 1)
    (hsupport : ∀ x : Fin 3, 0 < P (X₁ ⁻¹' {x})) :
    (∫ ω, interactionPhenotype 5 2 X₁ X₂ ε ω ∂(P[|X₁ ⁻¹' {0}])) = 5 ∧
      (∫ ω, interactionPhenotype 5 2 X₁ X₂ ε ω ∂(P[|X₁ ⁻¹' {1}])) = 7 ∧
      (∫ ω, interactionPhenotype 5 2 X₁ X₂ ε ω ∂(P[|X₁ ⁻¹' {2}])) = 9 ∧
      variance (interactionPhenotype 5 2 X₁ X₂ ε) (P[|X₁ ⁻¹' {0}]) = 1 ∧
      variance (interactionPhenotype 5 2 X₁ X₂ ε) (P[|X₁ ⁻¹' {1}]) = 5 ∧
      variance (interactionPhenotype 5 2 X₁ X₂ ε) (P[|X₁ ⁻¹' {2}]) = 17 ∧
      IsVarianceQTL P X₁ (interactionPhenotype 5 2 X₁ X₂ ε) := by
  have h := interaction_conditional_moments P X₁ X₂ ε 5 2 1 1 1
    hX₁ hX₂ hε hX₂L2 hεL2 hpair hnoise hmean hcentered hpartnerVariance hnoiseVariance
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert (h.1 0 (hsupport 0)).1 using 1; norm_num
  · convert (h.1 1 (hsupport 1)).1 using 1; norm_num
  · convert (h.1 2 (hsupport 2)).1 using 1; norm_num
  · convert (h.1 0 (hsupport 0)).2 using 1; norm_num
  · convert (h.1 1 (hsupport 1)).2 using 1; norm_num
  · convert (h.1 2 (hsupport 2)).2 using 1; norm_num
  · exact h.2.1 (by norm_num) (by norm_num) ⟨0, 2, hsupport 0, hsupport 2, by norm_num⟩

end DomainsTest.Biology.StatisticalGenetics.DeviationRegressionModel
