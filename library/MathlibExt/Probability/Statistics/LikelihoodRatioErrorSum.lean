/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# The likelihood-ratio test minimizes the sum of the two error probabilities

For two finite measures `μ` and `ν` on a finite type, the event `M` that `ν` gives a point at
least as much mass as `μ` does (the likelihood-ratio test that prefers `ν`, ties included) has
`μ M + ν Mᶜ ≤ μ A + ν Aᶜ` for every event `A`: no test has a smaller sum of its two error
probabilities.

## References

* [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based phylogeny
  inference* (equation (4))][roch2017phase], which presents this inequality, for
  probability measures, as a standard fact of hypothesis testing.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.LikelihoodRatioErrorSum

open MeasureTheory

variable {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **The likelihood-ratio test minimizes the sum of the two error probabilities.** Let `μ`
and `ν` be measures on a finite type with measurable singletons, and let `M` be the set of
points `x` with `μ {x} ≤ ν {x}`, where the likelihood-ratio test prefers `ν` (ties included).
For every set `A`, `μ M + ν Mᶜ ≤ μ A + ν Aᶜ`.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (equation (4))][roch2017phase], which presents it, for
probability measures, as a standard fact of hypothesis testing. -/
theorem errorSum_le (μ ν : Measure α) (A : Set α) :
    μ {x | μ {x} ≤ ν {x}} + ν {x | μ {x} ≤ ν {x}}ᶜ ≤ μ A + ν Aᶜ := by
  classical
  have := Fintype.ofFinite α
  have hsum : ∀ (ρ : Measure α) (s : Set α), ρ s = ∑ x, s.indicator (fun y => ρ {y}) x := by
    intro ρ s
    rw [← Set.coe_toFinset s, ← sum_measure_singleton (s := s.toFinset) (μ := ρ),
      ← Finset.sum_indicator_subset _ (Finset.subset_univ s.toFinset)]
  rw [hsum μ, hsum ν, hsum μ A, hsum ν Aᶜ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hM : μ {x} ≤ ν {x} <;> by_cases hA : x ∈ A <;>
    simp [Set.indicator, hM, hA, le_of_not_ge]

/-- **Probability of the likelihood-ratio preference event.** The event `{x | μ {x} ≤ ν {x}}` has
`μ`-probability at most `μ A + ν Aᶜ` for every set `A`, in real-valued form for finite measures on a
finite type with measurable singletons. This is the first inequality of the source's (5), stated
there for probability measures and one particular event `A`; it follows here from `errorSum_le`.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (equation (5))][roch2017phase]. -/
theorem measureReal_le_of_errorSum (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set α) : μ.real {x | μ {x} ≤ ν {x}} ≤ μ.real A + ν.real Aᶜ := by
  have h := errorSum_le μ ν A
  have h' : μ {x | μ {x} ≤ ν {x}} ≤ μ A + ν Aᶜ := le_trans le_self_add h
  simp only [Measure.real]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h'

end MathlibExt.Probability.Statistics.LikelihoodRatioErrorSum
