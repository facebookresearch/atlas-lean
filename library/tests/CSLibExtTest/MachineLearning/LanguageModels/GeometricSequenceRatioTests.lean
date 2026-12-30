/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.GeometricSequenceRatio
import Mathlib.Tactic.NormNum

/-!
# Tests for the sequence ratio of independent tokens

Two tokens, `false` and `true`, are equally likely under $\pi$; $\pi'$ gives them $1/4$ and $3/4$.

* The mean of the sequence ratio $s_2$ is $(2 + \sqrt 3)/4$.
* The mean log-ratio $\frac12 \log(3/4)$ is below $\log(9/10)$, so that $P(s_H \ge 9/10) \to 0$.

Each example assumes measurable tokens on a probability space, independent and identically
distributed, each token equal to `false` and to `true` with probability $1/2$; every other
hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.GeometricSequenceRatio

open MeasureTheory ProbabilityTheory Filter Topology
open Cslib.MachineLearning.LanguageModels.GeometricSequenceRatio

-- the second law of the tests: `3/4` on `true` and `1/4` on `false`
private noncomputable def law' (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

/-- The mean of the sequence ratio $s_2$ is $(2 + \sqrt 3)/4$. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Bool} (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hμ : ∀ t v, P.real (Y t ⁻¹' {v}) = 1 / 2) :
    ∫ ω, seqRatio (fun _ => 1 / 2) law' 2 (fun t => Y t ω) ∂P = (2 + Real.sqrt 3) / 4 := by
  rw [integral_seqRatio hY hind (μ := fun _ => 1 / 2) hμ (fun _ => by norm_num)
    (fun b => by unfold law'; split_ifs <;> norm_num) 2]
  simp only [Fintype.sum_bool, law', ite_true, Bool.false_eq_true, ite_false]
  have h1 : ((3 / 4 : ℝ) / (1 / 2)) ^ (1 / ((2 : ℕ) : ℝ)) = Real.sqrt (3 / 2) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have h2 : ((1 / 4 : ℝ) / (1 / 2)) ^ (1 / ((2 : ℕ) : ℝ)) = Real.sqrt (1 / 2) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [h1, h2]
  have hs : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have ht : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hst : Real.sqrt (3 / 2) * Real.sqrt (1 / 2) = Real.sqrt 3 / 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (3 / 2 : ℝ) * (1 / 2) = 3 / 2 ^ 2 by norm_num,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  nlinarith [hs, ht, hst]

/-- The mean log-ratio is below $\log(9/10)$, so that $P(s_H \ge 9/10) \to 0$. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Bool} (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hμ : ∀ t v, P.real (Y t ⁻¹' {v}) = 1 / 2) :
    Tendsto (fun H : ℕ => P.real {ω | 9 / 10 ≤ seqRatio (fun _ => 1 / 2) law' H
      (fun t => Y t ω)}) atTop (𝓝 0) := by
  have hc : (1 / 2 : ℝ) * Real.log (3 / 4) =
      ∑ v, (fun _ => (1 / 2 : ℝ)) v * Real.log (law' v / (fun _ => (1 / 2 : ℝ)) v) := by
    simp only [Fintype.sum_bool, law', ite_true, Bool.false_eq_true, ite_false]
    rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlt : (1 / 2 : ℝ) * Real.log (3 / 4) < Real.log (1 - 1 / 10) := by
    have h : Real.log (3 / 4) < Real.log ((9 / 10) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    norm_num at h ⊢
    linarith
  have := tendsto_measureReal_le_seqRatio hY hind (μ := fun _ => 1 / 2) hμ hc (by norm_num) hlt
  norm_num at this
  exact this

end CSLibExtTest.MachineLearning.LanguageModels.GeometricSequenceRatio
