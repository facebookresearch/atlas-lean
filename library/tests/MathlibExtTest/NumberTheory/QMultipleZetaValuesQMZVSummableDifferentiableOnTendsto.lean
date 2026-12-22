/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSummableDifferentiableOnTendsto

open PowerSeries Topology

namespace MetaMathlibExt

private noncomputable def sample : List (ℕ × Polynomial ℚ) :=
  [(2, Polynomial.X + Polynomial.X ^ 2), (1, 1)]

private lemma sample_pos : ∀ p ∈ sample, 1 ≤ p.1 := by
  norm_num [sample]

private lemma sample_degree : ∀ p ∈ sample, p.2.natDegree ≤ p.1 := by
  intro p hp
  simp only [sample, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  · simp

private lemma sample_zero : ∀ p ∈ sample.head?, p.2.eval 0 = 0 := by
  simp [sample]

example : Summable (fun n : ℕ => (↑(coeff n (qMZV sample) : ℚ) : ℂ) *
    (Complex.I / 2) ^ n) := by
  apply (qMZV_summable_differentiableOn_tendsto sample sample_pos sample_degree sample_zero).1
  rw [Complex.norm_div, Complex.norm_I, Complex.norm_two]
  norm_num

example : DifferentiableOn ℂ
    (fun τ : ℂ => ∑' n : ℕ, (↑(coeff n (qMZV sample) : ℚ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) {τ : ℂ | 0 < τ.im} :=
  (qMZV_summable_differentiableOn_tendsto sample sample_pos sample_degree sample_zero).2.1

example : Filter.Tendsto
    (fun q : ℝ => (1 - q) ^ 3 * ∑' n : ℕ, (↑(coeff n (qMZV sample) : ℚ) : ℝ) * q ^ n)
    (nhdsWithin 1 (Set.Iio 1)) (nhds (2 * multipleZetaValue [2, 1])) := by
  have h := qMZV_summable_differentiableOn_tendsto sample sample_pos sample_degree sample_zero
  have hlim := h.2.2 (2, Polynomial.X + Polynomial.X ^ 2) (by simp [sample]) le_rfl
  norm_num [sample] at hlim
  simpa [sample, mul_comm] using hlim

end MetaMathlibExt
