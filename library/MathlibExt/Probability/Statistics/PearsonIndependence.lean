/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GoodnessOfFit.Pearson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pearson's statistic for independence in a two-way table

The null model is fitted from the *same* table as the counts. We show that for positive sample
size its fitted probabilities sum to one, recover the double sum in terms of the margins, and
characterize vanishing by integer equalities. These are finite-table identities, not a
distributional limit.

## References

* [H. Cramér, *Mathematical Methods of Statistics*
  (§30.5, Table 30.5.1 and equation (30.5.1), pp. 442–443)][cramer1946methods].
-/

@[expose] public section

open Finset

namespace ProbabilityTheory.ContingencyTable

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (N : ι → κ → ℕ)

/-- Total number of observations in row `i`. -/
def rowTotal (i : ι) : ℕ := ∑ j, N i j

/-- Total number of observations in column `j`. -/
def colTotal (j : κ) : ℕ := ∑ i, N i j

/-- Sample size, computed from the counts rather than supplied as a parameter. -/
def total : ℕ := ∑ i, rowTotal N i

/-- Summing the column totals gives the same sample size as summing the row totals. -/
theorem sum_colTotal : ∑ j, colTotal N j = total N := by
  unfold colTotal total rowTotal
  rw [sum_comm]

/-- At positive sample size the fitted cell probability under independence is the product
of the observed marginal frequencies. At zero total all the weights are zero. -/
noncomputable def fittedProb (ij : ι × κ) : ℝ :=
  (rowTotal N ij.1 / (total N : ℝ)) * (colTotal N ij.2 / (total N : ℝ))

/-- Positive row totals on a nonempty row index set imply a positive sample size. -/
theorem total_pos [Nonempty ι] (hr : ∀ i, 0 < rowTotal N i) : 0 < total N :=
  sum_pos (fun i _ => hr i) univ_nonempty

/-- For positive margins and a nonempty sample the fitted distribution has full support. -/
theorem fittedProb_pos (hr : ∀ i, 0 < rowTotal N i) (hc : ∀ j, 0 < colTotal N j)
    (ij : ι × κ) : 0 < fittedProb N ij := by
  let _ : Nonempty ι := ⟨ij.1⟩
  have hn := total_pos N hr
  have hi := hr ij.1
  have hj := hc ij.2
  unfold fittedProb
  positivity

/-- Normalization only needs a nonempty sample, even if some margins vanish. -/
theorem sum_fittedProb (hn : 0 < total N) : ∑ ij, fittedProb N ij = 1 := by
  have h : (total N : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type]
  simp only [fittedProb, ← mul_sum, ← sum_div, ← Nat.cast_sum, sum_colTotal,
    div_self h, mul_one]
  exact div_self h

/-- **Pearson's chi-square statistic for independence in a two-way table.** For positive
row and column totals the expected count in cell `(i,j)` is the product of those totals
divided by the sample size. The definition extends to arbitrary tables by giving a cell
with zero expected count a zero contribution, as in `pearsonStatistic`.

Source: [H. Cramér, *Mathematical Methods of Statistics*
(§30.5, Table 30.5.1 and equation (30.5.1), pp. 442–443)][cramer1946methods]. -/
noncomputable def pearsonIndependence : ℝ :=
  pearsonStatistic (total N) (fittedProb N) (fun ij => N ij.1 ij.2)

/-- Cancellation of one factor of the sample size in the expected counts. -/
theorem total_mul_fittedProb (i : ι) (j : κ) :
    total N * fittedProb N (i, j) = (rowTotal N i : ℝ) * colTotal N j / total N := by
  by_cases h : (total N : ℝ) = 0
  · simp [fittedProb, h]
  · simp only [fittedProb]
    field_simp

/-- The margin formula with the common factor `n` pulled outside both sums. -/
theorem pearsonIndependence_eq_sum :
    pearsonIndependence N = (total N : ℝ) * ∑ i, ∑ j,
      ((N i j : ℝ) - (rowTotal N i : ℝ) * colTotal N j / total N) ^ 2 /
        ((rowTotal N i : ℝ) * colTotal N j) := by
  rw [pearsonIndependence, pearsonStatistic, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [total_mul_fittedProb, div_div_eq_mul_div, mul_comm _ (total N : ℝ), mul_div_assoc]

/-- The statistic is nonnegative, including on tables with empty rows. -/
theorem pearsonIndependence_nonneg : 0 ≤ pearsonIndependence N := by
  rw [pearsonIndependence, ← norm_sq_pearsonResidual (fun ij => show 0 ≤ fittedProb N ij by
    unfold fittedProb
    positivity)]
  exact sq_nonneg _

/-- With positive margins, the statistic vanishes exactly when the observed frequencies
factor. This criterion uses only natural numbers and requires no division. -/
theorem pearsonIndependence_eq_zero_iff (hr : ∀ i, 0 < rowTotal N i)
    (hc : ∀ j, 0 < colTotal N j) :
    pearsonIndependence N = 0 ↔ ∀ i j, N i j * total N = rowTotal N i * colTotal N j := by
  rw [pearsonIndependence, pearsonStatistic, sum_eq_zero_iff_of_nonneg]
  · simp only [mem_univ, forall_const, Prod.forall, total_mul_fittedProb]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    let _ : Nonempty ι := ⟨i⟩
    have hn : (total N : ℝ) ≠ 0 := by exact_mod_cast (total_pos N hr).ne'
    have hi : (rowTotal N i : ℝ) ≠ 0 := by exact_mod_cast (hr i).ne'
    have hj : (colTotal N j : ℝ) ≠ 0 := by exact_mod_cast (hc j).ne'
    rw [div_eq_zero_iff, or_iff_left (div_ne_zero (mul_ne_zero hi hj) hn),
      sq_eq_zero_iff, sub_eq_zero, eq_div_iff hn]
    exact_mod_cast Iff.rfl
  · intro ij _
    exact div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (fittedProb_pos N hr hc ij).le)

/-- Exchanging the two categorical variables preserves the statistic. -/
theorem pearsonIndependence_transpose :
    pearsonIndependence (fun j i => N i j) = pearsonIndependence N := by
  have ht : total (fun j i => N i j) = total N := sum_colTotal N
  rw [pearsonIndependence_eq_sum, pearsonIndependence_eq_sum, ht, sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [rowTotal, colTotal, mul_comm]

end ProbabilityTheory.ContingencyTable
