/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MixtureOfExpertsCapacity
import MathlibExt.InformationTheory.RandomFlatOutputError
import MathlibExt.Probability.Statistics.Experiment.Assignment
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for tokens dropped by the capacity of experts

The routes are the coordinates of the product of uniform laws on the sets of $k$ experts, so they
are independent and uniform.

* With $2$ tokens, $2$ experts, top-$1$ routing and the capacity $1$, the expected share of dropped
  tokens is $1/4$; it equals the mean absolute deviation of the load from its mean $1$, divided by
  twice that mean, as De Moivre's formula of the mean absolute deviation gives it.
* With $3$ tokens, $k = E = 2$ and the capacity $1$, every expert receives every token and the
  expected share of dropped assignments is $2/3$; with the capacity $3$ it is $0$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.MixtureOfExpertsCapacity

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.MixtureOfExpertsCapacity
  MathlibExt.InformationTheory.RandomFlatOutputError

-- the uniform law on the sets of `k` experts among `E`
private noncomputable abbrev U (E k : ℕ) : Measure (Finset (Fin E)) :=
  Measure.uniformOfFinset (univ.powersetCard k)

private instance : IsProbabilityMeasure (U 2 1) :=
  MathlibExt.Probability.Statistics.Experiment.isProbabilityMeasure_completeRandomization
    (by simp)

private instance : IsProbabilityMeasure (U 2 2) :=
  MathlibExt.Probability.Statistics.Experiment.isProbabilityMeasure_completeRandomization
    (by simp)

-- the routes of the tokens are independent
private lemma indep (T E k : ℕ) [IsProbabilityMeasure (U E k)] :
    iIndepFun (fun (t : Fin T) (ω : Fin T → Finset (Fin E)) => ω t)
      (Measure.pi fun _ => U E k) :=
  iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable

-- each route is uniform on the sets of `k` experts
private lemma uniform (T E k : ℕ) [IsProbabilityMeasure (U E k)] (t : Fin T) :
    HasLaw (fun ω : Fin T → Finset (Fin E) => ω t) (U E k) (Measure.pi fun _ => U E k) :=
  (measurePreserving_eval (fun _ => U E k) t).hasLaw

/-- With $2$ tokens, $2$ experts, top-$1$ routing and the capacity $1$, the expected share of
dropped tokens is $1/4$. -/
example : ∫ ω, (dropped 1 (fun t => (fun ω : Fin 2 → Finset (Fin 2) => ω t) ω) : ℝ) / (1 * 2)
    ∂(Measure.pi fun _ => U 2 1) = 1 / 4 := by
  have h := integral_dropped_div (indep 2 2 1) (uniform 2 2 1) (by norm_num) (by norm_num)
    (by norm_num) 1
  push_cast at h
  rw [h]
  norm_num [binomTail, Finset.sum_Icc_succ_top]

/-- At the capacity factor $1$, with $2$ tokens, $2$ experts and top-$1$ routing, the share $1/4$ is
the mean absolute deviation of the load, a binomial count of mean $1$, divided by twice its mean,
by De Moivre's formula. -/
example : binMean (1 / 2) 2 (fun j => |(j : ℝ) - (1 + 1 : ℕ) * (1 / 2)|) / (2 * 1) = 1 / 4 := by
  rw [binomial_deviation (1 / 2) 1 1 (by norm_num) (by norm_num)]
  norm_num [atom]

/-- With $3$ tokens, $k = E = 2$ and the capacity $1$, the expected share of dropped assignments is
$2/3$. -/
example : ∫ ω, (dropped 1 (fun t => (fun ω : Fin 3 → Finset (Fin 2) => ω t) ω) : ℝ) / (2 * 3)
    ∂(Measure.pi fun _ => U 2 2) = 2 / 3 := by
  have h := integral_dropped_div (indep 3 2 2) (uniform 3 2 2) (by norm_num) (by norm_num)
    (by norm_num) 1
  push_cast at h
  rw [h]
  norm_num [binomTail, Finset.sum_Icc_succ_top]

/-- With $3$ tokens, $k = E = 2$ and the capacity $3$, no assignment is dropped on average. -/
example : ∫ ω, (dropped 3 (fun t => (fun ω : Fin 3 → Finset (Fin 2) => ω t) ω) : ℝ) / (2 * 3)
    ∂(Measure.pi fun _ => U 2 2) = 0 := by
  have h := (integral_dropped_div_eq_zero_iff (indep 3 2 2) (uniform 3 2 2) (by norm_num)
    (by norm_num) (by norm_num) 3).2 le_rfl
  push_cast at h
  exact h

end CSLibExtTest.MachineLearning.MixtureOfExpertsCapacity
