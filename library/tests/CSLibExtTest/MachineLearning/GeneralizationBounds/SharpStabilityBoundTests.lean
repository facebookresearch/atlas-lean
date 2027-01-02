/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.SharpStabilityBound
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the high-probability generalization of uniformly stable algorithms

* For $n \ge 1$ independent fair bits and the constant algorithm whose loss is the bit, the
  empirical mean is within $16 \sqrt{(1 + \ln(1/\delta))/n}$ of $1/2$ with probability at least
  $1 - \delta$, for every $\delta > 0$.
* For $4096$ copies of one fair bit and $\delta = 1/2$, the event of the bound has probability $0$.

The first example holds for every $n \ge 1$ and $\delta > 0$, taken as variables; the second has no
hypothesis.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.SharpStabilityBound

open MeasureTheory CSLibExt.MachineLearning.GeneralizationBounds

-- the law of a fair bit
private noncomputable def fairBit : Measure Bool :=
  (PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])).toMeasure

private instance : IsProbabilityMeasure fairBit := by
  unfold fairBit
  infer_instance

private lemma fairBit_true : fairBit.real {true} = 1 / 2 := by
  rw [measureReal_def, fairBit, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply]
  norm_num

/-- For $n \ge 1$ independent fair bits and the constant algorithm whose loss is the bit, the
empirical mean is within $16 \sqrt{(1 + \ln(1/\delta))/n}$ of $1/2$ with probability at least
$1 - \delta$. -/
example (n : ℕ) [NeZero n] (δ : ℝ) (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n => fairBit).real
      {S | |risk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) fairBit () -
          empiricalRisk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) S ()| ≤
        600 * 0 * Real.log n * (1 + Real.log (1 / δ)) +
          16 * 1 * √((1 + Real.log (1 / δ)) / n)} :=
  highProbability_generalization_of_uniformlyStable fairBit
    (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) (fun _ => ()) 0 1 δ hδ
    ((measurable_of_finite (fun z : Bool => (z.toNat : ℝ))).comp measurable_snd)
    (fun S z => by cases z <;> norm_num) (fun S i z' z => by simp)

/-- For $4096$ copies of one fair bit and $\delta = 1/2$, the event of the bound has probability
$0$. -/
example : (fairBit.map fun b : Bool => fun _ : Fin 4096 => b).real
      {S | |risk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) fairBit () -
          empiricalRisk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) S ()| ≤
        600 * 0 * Real.log 4096 * (1 + Real.log (1 / (1 / 2))) +
          16 * 1 * √((1 + Real.log (1 / (1 / 2))) / 4096)} = 0 := by
  have h := (gap_of_copies_of_one_bit (n := 4096) fairBit fairBit_true (δ := 1 / 2) ?_).2.2
  · simpa using h
  · have h2 : Real.log (1 / (1 / 2)) = Real.log 2 := by norm_num
    rw [h2]
    have := Real.log_two_lt_d9
    push_cast
    linarith

end CSLibExtTest.MachineLearning.GeneralizationBounds.SharpStabilityBound
