/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.SeededSampleAlgorithm

/-!
# Replicable learning

A sample algorithm is replicable when two runs on independent samples from the same input
law rarely disagree if they share a seed but not their remaining randomness. Replicability is
relative to a family of input laws and is strong when that family includes all input laws.
The one-run accuracy and real-valued estimation criteria are in `SeededSampleAlgorithm`.

## References

* Russell Impagliazzo, Rex Lei, Toniann Pitassi, and Jessica Sorrell,
  *Reproducibility in Learning*, STOC 2022, pp. 818–831, Definition 1.1
  (<https://arxiv.org/abs/2201.08430>). The formulation here allows additional private
  randomness and makes the family of input laws explicit.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm

variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y] {m : ℕ}

/-- **Replicable algorithms with shared randomness.** Let `A` be an `m`-sample algorithm
on measurable spaces `X`, `Ω`, and `Y`, with measurable equality on `Y`. For each probability
law `D ∈ 𝒟`, draw one seed, two independent `m`-samples from `D` independently of the seed,
and, given the seed and samples, draw independently from the two output laws. The probability
that the outputs differ must be at most `ρ : ℝ≥0∞`. Strong replicability uses the family
`Set.univ`; an empty family imposes no condition.

This is the disagreement form of Definition 1.1 in Russell Impagliazzo, Rex Lei, Toniann Pitassi,
and Jessica Sorrell, *Reproducibility in Learning* (STOC 2022), with the family made explicit
and private randomness allowed. -/
def IsReplicable [MeasurableEq Y] (A : SeededSampleAlgorithm X Ω Y m)
    (𝒟 : Set (ProbabilityMeasure X)) (ρ : ℝ≥0∞) : Prop :=
  ∀ D ∈ 𝒟, (A.sharedSeedOutputLaw D : Measure (Y × Y)) {y | y.1 ≠ y.2} ≤ ρ

/-- **Disagreement criterion for replicability.** With measurable equality on the output space,
replicability at bound `ρ` is equivalent to having shared-seed disagreement probability at most
`ρ` on each member of the family. -/
theorem isReplicable_iff [MeasurableEq Y] (A : SeededSampleAlgorithm X Ω Y m)
    (𝒟 : Set (ProbabilityMeasure X)) (ρ : ℝ≥0∞) :
    A.IsReplicable 𝒟 ρ ↔
      ∀ D ∈ 𝒟, (A.sharedSeedOutputLaw D : Measure (Y × Y)) {y | y.1 ≠ y.2} ≤ ρ := by
  unfold IsReplicable
  rfl

end Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm
