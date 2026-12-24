/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Supports of probability families and measurable maps -/

@[expose] public section

set_option autoImplicit false

namespace MeasureTheory.ProbabilityMeasure

open Set

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- **Support of a family of probability measures.** The intersection of the closed sets to which
all laws in the family give full mass. The definition also accepts an empty family, in which
case the intersection is over all closed sets. No relation between the topology and the
σ-algebra is required to form this intersection.

Source: B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated discrete-time models*,
Ann. Appl. Probab. 25(2) (2015), 823–859, [§4.1, Lemma 4.2](https://arxiv.org/abs/1305.6008v3)
(PDF p. 18) for the definition in the nonempty, Euclidean case. -/
noncomputable def familySupport (laws : Set (ProbabilityMeasure E)) : Set E :=
  ⋂₀ {A | IsClosed A ∧ ∀ μ ∈ laws, (μ : Measure E) A = 1}

/-- **Quasi-sure support of a map.** The family support of the pushforwards of the given laws
under `X`. This uses Mathlib's total `ProbabilityMeasure.map`; for a measurable `X` each
pushforward is the law of `X` under the corresponding prior.

Source: B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated discrete-time models*,
Ann. Appl. Probab. 25(2) (2015), 823–859, [§4.1, Lemma 4.2](https://arxiv.org/abs/1305.6008v3)
(PDF p. 18) for measurable maps into Euclidean space and nonempty families. -/
noncomputable def quasiSureSupport {Ω : Type*} [MeasurableSpace Ω]
    (priors : Set (ProbabilityMeasure Ω)) (X : Ω → E) : Set E :=
  familySupport ((fun P : ProbabilityMeasure Ω => P.map X) '' priors)

end MeasureTheory.ProbabilityMeasure
