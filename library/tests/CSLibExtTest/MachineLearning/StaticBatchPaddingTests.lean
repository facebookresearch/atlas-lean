/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StaticBatchPadding
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the steps wasted by static batching

In the random-length examples, the token counts before stopping are coordinates of a product of
geometric laws of parameter $1/2$, so that independence and the marginal laws are proved. The other
examples evaluate formulas or their limit.

* With $B = 2$ generations and the stop probability $1/2$, the batch takes $8/3$ steps on average,
  and the ratio of the mean number of useful slot-steps to the mean number of slot-steps held is
  $3/4$.
* With the stop probability $1$, the formula for the mean number of steps gives $1$ for $B = 3$.
* For $B = 2$, the value $1/(q\,m(q))$ tends to $1/H_2 = 2/3$ as $q$ tends to $0$ from above.

The examples assume no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.StaticBatchPadding

open MeasureTheory ProbabilityTheory Filter Topology Cslib.MachineLearning.StaticBatchPadding

-- the stop probability one half
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma half_ne_zero : half ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  simp [half] at this

-- the numbers of tokens of two generations, independent
private lemma indep :
    iIndepFun (fun (j : Fin 2) (ω : Fin 2 → ℕ) => ω j)
      (Measure.pi fun _ => geometricMeasure half) :=
  iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable

-- each has the geometric law of parameter one half
private lemma law (j : Fin 2) :
    HasLaw (fun ω : Fin 2 → ℕ => ω j) (geometricMeasure half)
      (Measure.pi fun _ => geometricMeasure half) :=
  (measurePreserving_eval (fun _ => geometricMeasure half) j).hasLaw

/-- With $B = 2$ and the stop probability $1/2$, the batch takes $8/3$ steps on average. -/
example : ∫ ω, (batchSteps (fun j => (fun ω : Fin 2 → ℕ => ω j) ω) : ℝ)
    ∂(Measure.pi fun _ => geometricMeasure half) = 8 / 3 := by
  rw [integral_batchSteps half_ne_zero indep law, meanBatchSteps]
  norm_num [Finset.sum_Icc_succ_top, half]

/-- With $B = 2$ and the stop probability $1/2$, the ratio of the mean number of useful slot-steps
to the mean number of slot-steps held is $3/4$. -/
example : (∫ ω, ((∑ j, ((fun ω : Fin 2 → ℕ => ω j) ω + 1) : ℕ) : ℝ)
      ∂(Measure.pi fun _ => geometricMeasure half)) /
      (2 * ∫ ω, (batchSteps (fun j => (fun ω : Fin 2 → ℕ => ω j) ω) : ℝ)
        ∂(Measure.pi fun _ => geometricMeasure half)) = 3 / 4 := by
  have h := usefulShare_eq (by norm_num) half_ne_zero indep law
  simp only [Nat.cast_ofNat] at h
  rw [h, meanBatchSteps]
  norm_num [Finset.sum_Icc_succ_top, half]

/-- With the stop probability $1$, the formula gives one step for a batch of three generations. -/
example : meanBatchSteps 3 1 = 1 := by
  norm_num [meanBatchSteps, Finset.sum_Icc_succ_top]

/-- For $B = 2$, the value $1/(q\,m(q))$ tends to $2/3$ as $q$ tends to $0$ from above. -/
example : Tendsto (fun q : ℝ => 1 / (q * meanBatchSteps 2 q)) (𝓝[>] 0) (𝓝 (2 / 3)) := by
  have h := tendsto_usefulShare (B := 2) (by norm_num)
  have hH : (1 : ℝ) / (harmonic 2 : ℝ) = 2 / 3 := by
    norm_num [harmonic]
  rwa [hH] at h

end CSLibExtTest.MachineLearning.StaticBatchPadding
