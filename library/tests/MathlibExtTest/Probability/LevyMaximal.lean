/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LevyMaximal

/-! # Tests for `MathlibExt.Probability.LevyMaximal`

* The classical form, with the maximum over `1 ≤ k ≤ n`, follows from the stated one.
* The negated family satisfies the hypotheses, which gives the lower-tail form.
-/

namespace MathlibExtTest.LevyMaximal

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

-- Test section: the maximum over `1 ≤ k ≤ n`, as Lévy's inequality is usually stated.
example (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ) (t : ℝ) :
    μ.real {ω | ∃ k ∈ Icc 1 n, t ≤ ∑ i ∈ range k, X i ω} ≤
      2 * μ.real {ω | t ≤ ∑ i ∈ range n, X i ω} := by
  have hsub : {ω | ∃ k ∈ Icc 1 n, t ≤ ∑ i ∈ range k, X i ω} ⊆
      {ω | ∃ k ≤ n, t ≤ ∑ i ∈ range k, X i ω} :=
    fun ω ⟨k, hk, h⟩ => ⟨k, (mem_Icc.1 hk).2, h⟩
  exact (measureReal_mono hsub).trans (measure_exists_sum_range_ge_le_two_mul hX hind hsym n t).1

-- Test section: the lower tail, from the negated family.
example (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω => -X i ω) μ μ) (n : ℕ) (t : ℝ) :
    μ.real {ω | ∃ k ≤ n, ∑ i ∈ range k, X i ω ≤ -t} ≤
      2 * μ.real {ω | ∑ i ∈ range n, X i ω ≤ -t} := by
  have hind' : iIndepFun (fun i ω => -X i ω) μ :=
    hind.comp (fun _ => Neg.neg) fun _ => measurable_neg
  have hsym' : ∀ i, IdentDistrib (fun ω => -X i ω) (fun ω => -(-X i ω)) μ μ := fun i => by
    simpa using (hsym i).symm
  have h := (measure_exists_sum_range_ge_le_two_mul (X := fun i ω => -X i ω)
    (fun i => (hX i).neg) hind' hsym' n t).1
  simp only [sum_neg_distrib, le_neg] at h
  exact h

end MathlibExtTest.LevyMaximal
