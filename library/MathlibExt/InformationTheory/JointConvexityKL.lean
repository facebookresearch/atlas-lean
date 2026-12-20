/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.DonskerVaradhanFormula
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace InformationTheory

open MeasureTheory Real Set
open scoped ENNReal NNReal
open MathlibExt.InformationTheory.DonskerVaradhan

/-- **Joint convexity of relative entropy.** Mixing two pairs of probability measures with
the same nonnegative weights summing to one gives KL divergence at most the weighted sum
of the component divergences. The divergences are in nats and may be infinite.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of 16 August 2024, §5.1, Theorem 5.1 and Remark 5.2, pp. 91–92.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem klDiv_joint_convex {Ω : Type*} [MeasurableSpace Ω] (μ ν ρ σ : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] (a b : ℝ≥0) (hab : a + b = 1) :
    klDiv (a • μ + b • ρ) (a • ν + b • σ) ≤
      (a : ℝ≥0∞) * klDiv μ ν + (b : ℝ≥0∞) * klDiv ρ σ := by
  have hprob (p q : Measure Ω) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
      IsProbabilityMeasure (a • p + b • q) := ⟨by
    simp only [add_apply, smul_apply, measure_univ, ← add_smul, hab, one_smul]⟩
  let := hprob μ ρ
  let := hprob ν σ
  rw [klDiv_eq_iSup]
  refine iSup₂_le fun f ⟨hf,c,hc⟩ => ?_
  have hint (p q : Measure Ω) (g : Ω → ℝ) (hp : Integrable g p) (hq : Integrable g q) :
      ∫ x, g x ∂(a • p + b • q) = a * (∫ x, g x ∂p) + b * (∫ x, g x ∂q) := by
    rw [integral_add_measure hp.smul_measure_nnreal hq.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]; rfl
  let E := fun p : Measure Ω => ∫ x, exp (f x) ∂p
  let L := fun p q : Measure Ω => (∫ x, f x ∂p) - log (E q)
  have hpos (p : Measure Ω) [IsProbabilityMeasure p] : 0 < E p :=
    integral_exp_pos (integrable_of_bounded (μ := p) hf hc).2
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (hpos ν) (hpos σ) a.coe_nonneg b.coe_nonneg
    (show (a:ℝ) + b = 1 by exact_mod_cast hab)
  simp only [smul_eq_mul] at hlog
  rw [hint μ ρ f (integrable_of_bounded hf hc).1 (integrable_of_bounded hf hc).1,
    hint ν σ (fun x => exp (f x)) (integrable_of_bounded hf hc).2 (integrable_of_bounded hf hc).2]
  refine (ENNReal.ofReal_le_ofReal (show _ ≤ (a:ℝ) * L μ ν + (b:ℝ) * L ρ σ by
    dsimp only [L, E] at *; linarith only [hlog])).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_of_nonneg_left (ofReal_integral_sub_log_integral_exp_le_klDiv hf hc) bot_le
  · rw [ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_of_nonneg_left (ofReal_integral_sub_log_integral_exp_le_klDiv hf hc) bot_le

end InformationTheory
