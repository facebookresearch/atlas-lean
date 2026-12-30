/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Independence.FiniteUnion

open MeasureTheory ProbabilityTheory Set

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Bool → Set Ω} (h : iIndepSet A μ) (hm : ∀ i, MeasurableSet (A i)) :
    μ.real (A false ∪ A true) = 1 - (1 - μ.real (A false)) * (1 - μ.real (A true)) := by
  have hu : (⋃ i : Bool, A i) = A false ∪ A true := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨b, hb⟩
      cases b with
      | false => exact Or.inl hb
      | true => exact Or.inr hb
    · exact fun hω ↦ hω.elim (fun hf ↦ ⟨false, hf⟩) (fun ht ↦ ⟨true, ht⟩)
  simpa [Finset.prod_insert, hu, mul_comm] using
    h.probReal_biUnion_eq_one_sub_prod ({false, true} : Finset Bool) (fun i _ ↦ hm i)
