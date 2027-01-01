/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ToleranceLimits
import Mathlib.Tactic.NormNum

/-!
# Tests for tolerance limits

* With $2$ runs, the interval between them holds half of a continuous law with probability $1/4$.
* With $93$ runs, the interval from the smallest to the largest result holds $95$ percent of a
  continuous law with probability at least $95$ percent.
* With $59$ runs, each below $\xi$ with probability at most $19/20$, the largest result is at least
  $\xi$ with probability at least $95$ percent.
* For two independent fair coins with values $0$ and $1$, the larger value is $1$ with probability
  $3/4 = 1 - (1/2)^2$.

The first three examples assume independent measurable runs on a probability space; the first two
also assume a common law whose distribution function is continuous, and the third that each run is
below $\xi$ with probability at most $19/20$. Every hypothesis of the last example is proved.
-/

open MeasureTheory Set ProbabilityTheory MathlibExt.Probability
  MathlibExt.Probability.Statistics.Measurement

-- With two runs, the interval between them holds half of a continuous law with probability 1/4.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hF : Continuous (cdf ν)) {X : Fin 2 → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) (hlaw : ∀ j, μ.map (X j) = ν) :
    μ.real {ω | 1 / 2 ≤ ν.real (Icc (orderStatistic (fun j => X j ω) 0)
      (orderStatistic (fun j => X j ω) 1))} = 1 / 4 := by
  have h := (measureReal_coverage_min_max hF hX hind hlaw le_rfl (p := 1 / 2) (by norm_num)
    (by norm_num)).1
  norm_num at h ⊢
  exact h

-- With 93 runs, the interval between the extremes holds 95 percent of a continuous law with
-- probability at least 95 percent.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hF : Continuous (cdf ν)) {X : Fin 93 → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) (hlaw : ∀ j, μ.map (X j) = ν) :
    19 / 20 ≤ μ.real {ω | 19 / 20 ≤ ν.real (Icc (orderStatistic (fun j => X j ω) 0)
      (orderStatistic (fun j => X j ω) 92))} := by
  have h := (measureReal_coverage_min_max hF hX hind hlaw (by norm_num) (p := 19 / 20)
    (by norm_num) (by norm_num)).1
  have h93 := isLeast_number_of_runs.2.1.2
  norm_num at h h93 ⊢
  rw [h]
  linarith

-- With 59 runs, each below ξ with probability at most 19/20, the largest is at least ξ with
-- probability at least 95 percent.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin 59 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) {ξ : ℝ}
    (hξ : ∀ j, μ.real {ω | X j ω < ξ} ≤ 19 / 20) :
    19 / 20 ≤ μ.real {ω | ξ ≤ orderStatistic (fun j => X j ω) 58} := by
  have h := (measureReal_le_orderStatistic_last hX hind (by norm_num) (p := 19 / 20)).1 hξ
  have h59 := isLeast_number_of_runs.1.1
  norm_num at h h59 ⊢
  linarith

-- A coin with values 0 and 1.
private noncomputable def coin : Measure ℝ := (2⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)

private instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

-- Two independent fair coins with values 0 and 1: the larger is 1 with probability 3/4.
example : (Measure.pi fun _ : Fin 2 => coin).real
    {ω | 1 ≤ orderStatistic (fun j => ω j) 1} = 3 / 4 := by
  have hind : iIndepFun (fun j (ω : Fin 2 → ℝ) => ω j) (Measure.pi fun _ : Fin 2 => coin) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hp : ∀ j : Fin 2, (Measure.pi fun _ : Fin 2 => coin).real {ω | ω j < 1} = 1 / 2 := by
    intro j
    rw [show {ω : Fin 2 → ℝ | ω j < 1} = (fun ω => ω j) ⁻¹' Iio 1 from rfl,
      ← map_measureReal_apply (measurable_pi_apply j) measurableSet_Iio,
      (measurePreserving_eval (fun _ : Fin 2 => coin) j).map_eq]
    simp [coin, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, ENNReal.toReal_inv]
  have h := (measureReal_le_orderStatistic_last (fun j => measurable_pi_apply j) hind (by norm_num)
    (ξ := 1)).2 hp
  norm_num at h ⊢
  exact h
