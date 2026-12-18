/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Matching.RandomFullMatching
import Mathlib.Probability.Independence.Basic

/-!
# Tests for random full matching independent in types

* With a single agent there is no full matching, so for any measures no map is a random full
  matching independent in types.
* For the general predicate, outside the source's hypotheses: with two agents, the Dirac measure
  at one of them (which has an atom), one sample point and a single type, swapping the two agents
  is a random full matching independent in types.
* Through the specification: a map in the wanted predicate matches no agent with itself at any
  sample point.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Economics.RandomFullMatchingIndependentInTypesWanted
  Domains.Economics.Matching.RandomFullMatching

namespace DomainsTest.Economics.Matching.RandomFullMatching

-- With a single agent there is no full matching.
example (φ : Unit → Unit) : ¬ IsFullMatching Unit φ :=
  fun h => (h.2 ()).1 (Subsingleton.elim _ _)

-- Hence, for any measures, no map on a single agent is a random full matching independent in
-- types.
example {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω] (μ : Measure Unit) (P : Measure Ω)
    (mW : MeasurableSpace (Unit × Ω)) (K : ℕ) (α : Unit → Fin K) (π : Unit × Ω → Unit) :
    ¬ IsIndependentRandomFullMatching Unit Ω μ P mW K α π := by
  rintro ⟨⟨h, -⟩, -⟩
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  exact ((h ω).2 ()).1 (Subsingleton.elim _ _)

-- Two agents, the Dirac measure at one of them, one sample point and a single type: swapping the
-- agents is a random full matching independent in types.
example : IsIndependentRandomFullMatching Bool Unit (Measure.dirac true) (Measure.dirac ())
    inferInstance 1 (fun _ => 0) (fun z => !z.1) := by
  refine ⟨⟨fun _ => ⟨Bool.involutive_not.bijective, fun i => ⟨by cases i <;> simp,
    Bool.not_not i⟩⟩, measurable_const, Filter.Eventually.of_forall fun _ => ?_⟩,
    Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ =>
      indepFun_const_left _ _⟩
  exact ⟨aemeasurable_const, by simp⟩

variable (I Ω : Type*) [MeasurableSpace I] [MeasurableSpace Ω] (μ : Measure I)
  [IsProbabilityMeasure μ]
  (hμ : ∀ s, MeasurableSet s → 0 < μ s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
  (P : Measure Ω) [IsProbabilityMeasure P] (mW : MeasurableSpace (I × Ω))
  (Q : Measure[mW] (I × Ω)) (hQ : IsFubiniExtension μ P mW Q) (K : ℕ) (hK : 1 ≤ K)
  (α : I → Fin K) (hα : Measurable α)

-- Through the specification: a map in the predicate matches no agent with itself at any sample
-- point.
example (π : I × Ω → I)
    (h : (randomFullMatchingIndependentInTypes I Ω μ hμ P mW Q hQ K hK α hα).1 π) (ω : Ω)
    (i : I) : π (i, ω) ≠ i := by
  rw [(randomFullMatchingIndependentInTypes I Ω μ hμ P mW Q hQ K hK α hα).2] at h
  exact ((h.1.1 ω).2 i).1

end DomainsTest.Economics.Matching.RandomFullMatching
