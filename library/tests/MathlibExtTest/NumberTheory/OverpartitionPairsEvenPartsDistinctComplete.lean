/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.OverpartitionPairsEvenPartsDistinctComplete

/-!
# Tests for `MathlibExt.NumberTheory.OverpartitionPairsEvenPartsDistinctComplete`

Nonzero positive instantiations of all six Paksok–Saikia congruence theorems plus the generating
function identity and constant-term lemma, together with a genuinely checked negative boundary test
proving `bped_{3,3}(1) = 2` (so `4 ∤ bped_{3,3}(1)` and `8 ∤ bped_{3,3}(1)`).
-/

namespace MetaMathlibExt.OverpartitionPairsEvenPartsDistinctCompleteTest

open PowerSeries
open scoped PowerSeries.WithPiTopology

private instance : TopologicalSpace ℤ := ⊥
private instance : DiscreteTopology ℤ := ⟨rfl⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private lemma legendreSym_neg_six_13 : legendreSym 13 (-6) = -1 := by
  rw [legendreSym.eq_neg_one_iff 13]
  rintro ⟨x, hx⟩
  revert x hx
  decide

private lemma legendreSym_neg_two_5 : legendreSym 5 (-2) = -1 := by
  rw [legendreSym.eq_neg_one_iff 5]
  rintro ⟨x, hx⟩
  revert x hx
  decide

private lemma legendreSym_neg_one_7 : legendreSym 7 (-1) = -1 := by
  rw [legendreSym.eq_neg_one_iff 7]
  rintro ⟨x, hx⟩
  revert x hx
  decide

private lemma legendreSym_neg_three_5 : legendreSym 5 (-3) = -1 := by
  rw [legendreSym.eq_neg_one_iff 5]
  rintro ⟨x, hx⟩
  revert x hx
  decide

/-- Constant term test: `bped_{3,3}(0) = 1` and `bped_{3,6}(0) = 1`. -/
example : overpartitionPairEvenDistinct 3 3 0 = 1 ∧
    overpartitionPairEvenDistinct 3 6 0 = 1 :=
  ⟨overpartitionPairEvenDistinct_zero 3 3 (by decide) (by decide),
    overpartitionPairEvenDistinct_zero 3 6 (by decide) (by decide)⟩

/-- Generating function identity test for `(j, k) = (3, 3)`. -/
example :
    overpartitionPairEvenDistinctGF 3 3 * qEulerProduct 1 ^ 2 =
      qEulerProduct 4 ^ 2 *
        (∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 + 3 * i))) ^ 2 :=
  overpartitionPairEvenDistinctGF_mul_qEulerProduct_sq 3 3

/-- Positive test for Theorem 1 (`p = 13`, `k = 0`, `m = 1`, `α = 0`, `β = 0`). -/
example :
    (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 6727 ∧
      (8 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 747 := by
  have h := overpartitionPairEvenDistinct_three_three_congr_neg_six 13 (by decide)
    legendreSym_neg_six_13 0 1 0 0 (by decide)
  norm_num at h
  exact h

/-- Positive test for Theorem 2 (`p = 5`, `k = 0`, `m = 1`, `α = 0`, `β = 0`). -/
example :
    (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 1777 ∧
      (4 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 197 ∧
      (32 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 3555 ∧
      (32 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 1185 := by
  have h := overpartitionPairEvenDistinct_congr_neg_two_eleven 5 (by decide)
    legendreSym_neg_two_5 0 1 0 0 (by decide)
  norm_num at h
  exact h

/-- Positive test for Theorem 3 (`p = 5`, `k = 0`, `m = 1`, `α = 0`, `β = 0`). -/
example :
    (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 2677 ∧
      (8 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 297 ∧
      (32 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 5355 ∧
      (32 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 1785 := by
  have h := overpartitionPairEvenDistinct_congr_neg_two_nineteen 5 (by decide)
    legendreSym_neg_two_5 0 1 0 0 (by decide)
  norm_num at h
  exact h

/-- Positive test for Theorem 4 (`p = 7`, `k = 0`, `m = 1`, `α = 0`, `γ = 0`). -/
example :
    (8 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 619 ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 3717 ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 1239 := by
  have h := overpartitionPairEvenDistinct_congr_neg_one_five 7 (by decide)
    legendreSym_neg_one_7 0 1 0 0 (by decide)
  norm_num at h
  exact h

/-- Positive test for Theorem 5 (`p = 5`, `k = 0`, `m = 1`, `α = 0`, `β = 0`). -/
example :
    (8 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 667 ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 4005 ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 1335 := by
  have h := overpartitionPairEvenDistinct_congr_neg_three_thirteen 5 (by decide)
    legendreSym_neg_three_5 0 1 0 0 (by decide)
  norm_num at h
  exact h

/-- Positive test for Theorem 6 (`p = 7`, `k = 0`, `m = 1`, `α = 0`). -/
example :
    (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 2961 ∧
      (16 : ℤ) ∣ overpartitionPairEvenDistinct 3 6 987 := by
  have h := overpartitionPairEvenDistinct_three_six_congr_neg_one_five 7 (by decide)
    legendreSym_neg_one_7 0 1 0 (by decide)
  norm_num at h
  exact h

private lemma coeff_mul_range (n : ℕ) (F G : ℤ⟦X⟧) :
    coeff n (F * G) = ∑ i ∈ Finset.range (n + 1), coeff i F * coeff (n - i) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G)]

private lemma coeff_qEulerProduct_one_0 : coeff 0 (qEulerProduct 1) = 1 := by
  rw [qEulerProduct_one]
  have h0 : pentagonal 0 = 0 := by have := two_mul_natCast_pentagonal 0; omega
  rw [← h0, coeff_pentagonalSeries_pentagonal]
  rfl

private lemma coeff_qEulerProduct_one_1 : coeff 1 (qEulerProduct 1) = -1 := by
  rw [qEulerProduct_one]
  have h1 : pentagonal 1 = 1 := by have := two_mul_natCast_pentagonal 1; omega
  rw [← h1, coeff_pentagonalSeries_pentagonal]
  rfl

private lemma coeff_qEulerProduct_four_1 : coeff 1 (qEulerProduct 4) = 0 := by
  rw [qEulerProduct_eq_expand 4 (by decide)]
  exact coeff_expand_of_not_dvd 4 (by decide) _ (by decide)

private lemma coeff_tprod_three_0_and_1 :
    coeff 0 (∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 + 3 * i))) = 1 ∧
      coeff 1 (∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 + 3 * i))) = 0 := by
  let f : ℕ → ℤ⟦X⟧ := fun i => 1 + (X : ℤ⟦X⟧) ^ (3 + 3 * i)
  have hmp : Multipliable f := by
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
    intro n
    filter_upwards [Filter.eventually_ge_atTop n] with i hi
    rw [order_X_pow, Nat.cast_lt]
    omega
  have hfin : ∀ s : Finset ℕ, coeff 0 (∏ i ∈ s, f i) = 1 ∧ coeff 1 (∏ i ∈ s, f i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hf0 : coeff 0 (f a) = 1 := by simp [f]
      have hf1 : coeff 1 (f a) = 0 := by
        simp [f, coeff_X_pow, show (1 : ℕ) ≠ 3 + 3 * a by omega]
      constructor
      · rw [coeff_mul_range]; simp [hf0, ih.1]
      · rw [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
        simp [hf0, hf1, ih.1, ih.2]
  constructor
  · have ht0 := (PowerSeries.WithPiTopology.continuous_coeff ℤ 0).continuousAt.tendsto.comp
      hmp.hasProd
    have hconst : Filter.Tendsto (fun s : Finset ℕ => coeff 0 (∏ i ∈ s, f i))
        Filter.atTop (nhds 1) := by
      simp_rw [fun s => (hfin s).1]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht0 hconst
  · have ht1 := (PowerSeries.WithPiTopology.continuous_coeff ℤ 1).continuousAt.tendsto.comp
      hmp.hasProd
    have hconst : Filter.Tendsto (fun s : Finset ℕ => coeff 1 (∏ i ∈ s, f i))
        Filter.atTop (nhds 0) := by
      simp_rw [fun s => (hfin s).2]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 hconst

/-- Genuinely checked negative boundary test: `bped_{3,3}(1) = 2`, so `4 ∤ bped_{3,3}(1)` and
`8 ∤ bped_{3,3}(1)` (the congruences of Theorems 1–5 do not hold for unrestricted `n`). -/
example : ¬ (4 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 1 ∧
    ¬ (8 : ℤ) ∣ overpartitionPairEvenDistinct 3 3 1 := by
  have hgf := overpartitionPairEvenDistinctGF_mul_qEulerProduct_sq 3 3
  set G := overpartitionPairEvenDistinctGF 3 3
  set P := ∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 + 3 * i))
  have hP0 : constantCoeff P = 1 := by
    simpa [P, coeff_zero_eq_constantCoeff] using coeff_tprod_three_0_and_1.1
  have hP1 : coeff 1 P = 0 := coeff_tprod_three_0_and_1.2
  have h1sq0 : coeff 0 (qEulerProduct 1 ^ 2) = 1 := by
    rw [sq, coeff_mul_range]; simp [coeff_qEulerProduct_one_0]
  have h1sq1 : coeff 1 (qEulerProduct 1 ^ 2) = -2 := by
    rw [sq, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_qEulerProduct_one_0, coeff_qEulerProduct_one_1]
  have h4sq0 : coeff 0 (qEulerProduct 4 ^ 2) = 1 := by
    rw [sq, coeff_mul_range]
    have h0 : coeff 0 (qEulerProduct 4) = 1 := by
      rw [qEulerProduct_eq_expand 4 (by decide)]
      have h := coeff_expand_mul 4 (by decide) (pentagonalSeries ℤ) 0
      rw [mul_zero] at h
      rw [h]
      simpa [qEulerProduct_one] using coeff_qEulerProduct_one_0
    simp [h0]
  have h4sq1 : coeff 1 (qEulerProduct 4 ^ 2) = 0 := by
    rw [sq, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_qEulerProduct_four_1]
  have hR1 : coeff 1 (qEulerProduct 4 ^ 2 * P ^ 2) = 0 := by
    have hP2_0 : coeff 0 (P ^ 2) = 1 := by
      rw [sq, coeff_mul_range]; simp [hP0]
    have hP2_1 : coeff 1 (P ^ 2) = 0 := by
      rw [sq, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hP0, hP1]
    rw [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h4sq0, h4sq1, hP2_0, hP2_1]
  have hG0 : coeff 0 G = 1 := overpartitionPairEvenDistinct_zero 3 3 (by decide) (by decide)
  have hG1 : coeff 1 G = 2 := by
    have h := congrArg (coeff 1) hgf
    rw [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one, hR1] at h
    norm_num [h1sq0, h1sq1, hG0] at h
    linarith
  change ¬ (4 : ℤ) ∣ coeff 1 G ∧ ¬ (8 : ℤ) ∣ coeff 1 G
  rw [hG1]
  omega

end MetaMathlibExt.OverpartitionPairsEvenPartsDistinctCompleteTest
