/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.CausalIdentification

/-!
# A matched pair under the sharp null

With one treated unit in a pair, the difference in sample means is the treated outcome
minus the other unit's control outcome. The sharp null fixes both outcomes when treatment
is reassigned, so reversing the assignment only reverses the sign of this difference.
-/

namespace MathlibExt.Probability.Causality

/-- **Matched-pair differences under the sharp null.** Let `rC` and `rT` give the control
and treatment potential outcomes of units `0` and `1`. Suppose these outcomes agree for
each unit and exactly one unit belongs to the treated set `S`. Write `Z` for the treatment
indicators and `Y` for the observed treated-minus-control difference.

Then `Y = (Z 0 - Z 1) * (rC 0 - rC 1)`, and its absolute value is the absolute difference
of the control outcomes. Every real score determined by this magnitude agrees under `S`
and its complement, including when the outcomes tie. No assignment probabilities enter
these identities.

Source: [Q. Zhao, *On sensitivity value of pair-matched observational studies*
(arXiv:1702.03442v2, §2, p. 3, paragraphs immediately before and after (2.1))][zhao2017sensitivity].
The score equality follows from the magnitude identity. -/
public theorem diffInMeans_matched_pair_of_sharp_null
    (rC rT : Fin 2 → ℝ) (hnull : ∀ j, rT j = rC j) (S : Finset (Fin 2)) (hS : S.card = 1) :
    let Z : Fin 2 → ℝ := fun j => if j ∈ S then 1 else 0
    let Y := diffInMeans rC rT S
    Y = (Z 0 - Z 1) * (rC 0 - rC 1) ∧
      |Y| = |rC 0 - rC 1| ∧
      ∀ q : ℝ → ℝ, q |Y| = q |diffInMeans rC rT Sᶜ| := by
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS
  have c₀ : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have c₁ : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have hj : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hj j with rfl | rfl <;>
    simp [diffInMeans, sampleMean, hnull, c₀, c₁, abs_sub_comm]

end MathlibExt.Probability.Causality
