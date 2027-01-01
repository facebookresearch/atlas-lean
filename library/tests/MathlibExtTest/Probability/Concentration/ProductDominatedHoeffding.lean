/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.ProductDominatedHoeffding

/-!
# Tests for Hoeffding's inequality from a product bound on the moment-generating function

* For independent summands the hypothesis holds with equality, and the bound is Hoeffding's.
* The bound has the same constant as Mathlib's Hoeffding inequality with Hoeffding's lemma.
* A single bounded centred variable needs no independence at all.
-/

namespace MathlibExtTest.Probability.Concentration.ProductDominatedHoeffding

open MeasureTheory ProbabilityTheory Real MathlibExt.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- Independent summands: the moment-generating function of the sum is the product.
example {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    {s : Finset ι} {a b : ι → ℝ} (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    (hc : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ exp (-ε ^ 2 / (2 * ∑ i ∈ s, ((b i - a i) / 2) ^ 2)) :=
  measure_sum_ge_le_of_mgf_sum_le_prod (fun i _ => hm i) hb hc
    (fun _ _ => (h_indep.mgf_sum₀ hm s).le) hε

-- The constant is the one Mathlib's Hoeffding inequality gets from Hoeffding's lemma.
example {s : Finset ι} {a b : ι → ℝ} (ε : ℝ) :
    exp (-ε ^ 2 / (2 * ((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : NNReal) : ℝ))) =
      exp (-ε ^ 2 / (2 * ∑ i ∈ s, ((b i - a i) / 2) ^ 2)) := by
  push_cast
  simp [div_pow, sq_abs]

-- One bounded centred variable: `P (X ≥ ε) ≤ exp (-ε ^ 2 / (2 ((b - a) / 2) ^ 2))`.
example {X : Ω → ℝ} {a b : ℝ} (hm : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b)
    (hc : ∫ ω, X ω ∂P = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ X ω} ≤ exp (-ε ^ 2 / (2 * ((b - a) / 2) ^ 2)) := by
  have h := measure_sum_ge_le_of_mgf_sum_le_prod (X := fun _ : Unit => X) (s := {()})
    (a := fun _ => a) (b := fun _ => b) (by simpa using hm) (by simpa using hb)
    (by simpa using hc) (fun t _ => by simp) hε
  simpa using h

end MathlibExtTest.Probability.Concentration.ProductDominatedHoeffding
