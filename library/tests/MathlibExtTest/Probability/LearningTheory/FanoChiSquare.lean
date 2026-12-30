/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LearningTheory.FanoChiSquare

/-! # Tests for `MathlibExt.Probability.LearningTheory.FanoChiSquare`

* Identical laws: when every hypothesis has the law `Q`, every divergence is `0`, and every
  estimator errs with average probability at least `1 - 1 / M`.
* The bound in its other form: the average probability of a correct answer is at most
  `(1 + √(∑ i, χ²(P i ‖ Q))) / M`.
-/

namespace MathlibExtTest.Probability.LearningTheory.FanoChiSquare

open Finset MathlibExt.InformationTheory.ChiSquareDivergence

-- Test section: identical laws, so every divergence is `0` and the bound is `1 - 1 / M`.
example {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] (Q : PMF α)
    (est : α → ι) :
    1 - 1 / Fintype.card ι ≤
      (∑ i, ∑ a ∈ univ.filter (fun a => est a ≠ i), (Q a).toReal) / Fintype.card ι := by
  have h0 : chiSquareDiv Q Q = 0 := by simp [chiSquareDiv]
  have h := fano_chiSquare_finite (fun _ => Q) Q est (fun _ _ h => h)
  simpa [h0] using h

-- Test section: the average probability of a correct answer is at most
-- `(1 + √(∑ i, χ²(P i ‖ Q))) / M`.
example {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] (P : ι → PMF α)
    (Q : PMF α) (est : α → ι) (hQ : ∀ i a, Q a = 0 → P i a = 0) :
    (∑ i, ∑ a ∈ univ.filter (fun a => est a = i), (P i a).toReal) / Fintype.card ι ≤
      (1 + √(∑ i, (chiSquareDiv (P i) Q).toReal)) / Fintype.card ι := by
  have h := fano_chiSquare_finite P Q est hQ
  obtain ⟨a₀, -⟩ := Q.support_nonempty
  have : Nonempty ι := ⟨est a₀⟩
  have hM : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have herr : ∀ i, ∑ a ∈ univ.filter (fun a => est a ≠ i), (P i a).toReal =
      1 - ∑ a ∈ univ.filter (fun a => est a = i), (P i a).toReal := by
    intro i
    have h1 := Finset.sum_filter_add_sum_filter_not univ (fun a => est a = i)
      fun a => (P i a).toReal
    have h2 : ∑ a, (P i a).toReal = 1 := by
      rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_toReal_eq (P i).apply_ne_top,
        (P i).tsum_coe, ENNReal.toReal_one]
    linarith
  rw [Finset.sum_congr rfl fun i _ => herr i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [div_le_div_iff_of_pos_right hM]
  rw [le_div_iff₀ hM] at h
  have : 1 - 1 / (Fintype.card ι : ℝ) - √(∑ i, (chiSquareDiv (P i) Q).toReal) /
      Fintype.card ι = ((Fintype.card ι : ℝ) - 1 - √(∑ i, (chiSquareDiv (P i) Q).toReal)) /
      Fintype.card ι := by field_simp
  rw [this, div_mul_cancel₀ _ hM.ne'] at h
  linarith

end MathlibExtTest.Probability.LearningTheory.FanoChiSquare
