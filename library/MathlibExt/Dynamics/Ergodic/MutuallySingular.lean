/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Dynamics.Ergodic.Birkhoff

/-!
# Distinct ergodic invariant probability measures are mutually singular

When `T` is ergodic for two different probability measures `μ` and `ν` on `X`, some measurable
set has full `μ`-measure and is `ν`-null.

## Main results

* `Ergodic.exists_measure_eq_one_measure_eq_zero_of_ne`: the statement above.

## Implementation notes

Choose a measurable set `A` with `μ A ≠ ν A`. By the pointwise ergodic theorem
(`MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic`), applied to
`A.indicator 1` under each of the two measures, the Birkhoff averages of `A.indicator 1` tend to
`μ A` at `μ`-almost every point and to `ν A` at `ν`-almost every point. The set `S` is a
measurable `ν`-null set containing every point where the averages do not tend to `ν A`; its
complement consists of points where they tend to `ν A`, hence not to `μ A`, so it is `μ`-null.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace Ergodic

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ ν : Measure X}

/-- **Distinct ergodic invariant probability measures are mutually singular.** Suppose `μ` and `ν`
are probability measures on a measurable space `X` and the map `T` on `X` is ergodic for both: `T`
is measurable, preserves `μ` and `ν`, and every measurable set `A` with `T ⁻¹' A = A` has
`μ A ∈ {0, 1}` and `ν A ∈ {0, 1}`. If `μ ≠ ν`, then there is a measurable set `S` with `μ S = 1`
and `ν S = 0`.

Source: [K. Dajani and S. Dirksin, *A Simple Introduction to Ergodic Theory* (Theorem 2.1.2 (ii),
p. 39, and its proof, pp. 39–40; Definition 1.6.1, p. 20)][dajani2008ergodic]. -/
theorem exists_measure_eq_one_measure_eq_zero_of_ne [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Ergodic T μ) (hν : Ergodic T ν) (hne : μ ≠ ν) :
    ∃ S : Set X, MeasurableSet S ∧ μ S = 1 ∧ ν S = 0 := by
  obtain ⟨A, hA, hAne⟩ : ∃ A, MeasurableSet A ∧ μ A ≠ ν A := by
    by_contra! h
    exact hne (Measure.ext h)
  have hreal : μ.real A ≠ ν.real A := fun h =>
    hAne ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (measure_ne_top ν A)).mp h)
  have hμconv := MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic hμ
    ((integrable_const (1 : ℝ)).indicator hA)
  have hνconv := MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic hν
    ((integrable_const (1 : ℝ)).indicator hA)
  rw [show (A.indicator fun _ => (1 : ℝ)) = A.indicator 1 from rfl, integral_indicator_one hA]
    at hμconv hνconv
  set N := toMeasurable ν {x | ¬Tendsto (fun n => birkhoffAverage ℝ T (A.indicator 1) n x) atTop
    (𝓝 (ν.real A))} with hN
  refine ⟨N, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [← prob_compl_eq_zero_iff (measurableSet_toMeasurable _ _)]
    refine measure_mono_null ?_ (ae_iff.mp hμconv)
    intro x hx hxμ
    have hxν : Tendsto (fun n => birkhoffAverage ℝ T (A.indicator 1) n x) atTop
        (𝓝 (ν.real A)) := by
      by_contra h
      exact hx (subset_toMeasurable _ _ h)
    exact hreal (tendsto_nhds_unique hxμ hxν)
  · rw [hN, measure_toMeasurable]
    exact ae_iff.mp hνconv

end Ergodic
