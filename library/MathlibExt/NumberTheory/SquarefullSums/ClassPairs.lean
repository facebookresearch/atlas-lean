/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.RichSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weight of distinct supports in the same class

Cauchy–Schwarz applies to the total weight of each class. Dropping
the diagonal costs at most the absolute Euler correction.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset

private theorem diagonal_bound {p T : ℕ} {F : Finset (Finset ℕ)}
    (hf : F ⊆ (splitPrimes p T).powerset) :
    ∑ U ∈ F, weight U ^ 2 ≤ correction := by
  have he : ∑ U ∈ (splitPrimes p T).powerset, weight U ^ 2 =
      ∏ q ∈ splitPrimes p T, (1 + (1 / (2 * (q : ℝ))) ^ 2) := by
    rw [prod_one_add]
    simp only [weight, prod_pow]
  refine (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [he]
  refine le_trans ?_ (prod_correction_le (splitPrimes p T))
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro q hq
  have h : 1 ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.1.one_le
  apply add_le_add_right
  calc
    _ ≤ 2 / (q : ℝ) ^ 2 := by
      have : 0 < (q : ℝ) := by linarith
      field_simp
      norm_num
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h (by norm_num)) (by norm_num)

variable {C : Type*} [Fintype C]

open Classical in
private theorem same_class (F : Finset (Finset ℕ)) (c : Finset ℕ → C) :
    (∑ U ∈ F, weight U) ^ 2 ≤ Fintype.card C *
      ∑ z ∈ F ×ˢ F with c z.1 = c z.2, weight z.1 * weight z.2 := by
  classical
  let m (i : C) := ∑ U ∈ F with c U = i, weight U
  have hc : (∑ i, m i) ^ 2 ≤ Fintype.card C * ∑ i, m i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : C => (1 : ℝ)) m
  have he : ∑ i, m i ^ 2 =
      ∑ z ∈ F ×ˢ F with c z.1 = c z.2, weight z.1 * weight z.2 := by
    calc
      _ = ∑ U ∈ F, weight U * m (c U) := by
        rw [← sum_fiberwise F c]
        refine sum_congr rfl fun i _ => ?_
        rw [sq, show m i * m i = (∑ U ∈ F with c U = i, weight U) * m i from rfl, sum_mul]
        exact sum_congr rfl fun U hu => by rw [(mem_filter.mp hu).2]
      _ = _ := by
        rw [sum_filter, sum_product]
        refine sum_congr rfl fun U _ => ?_
        simp [m, mul_sum, sum_filter, eq_comm]
  rw [he, show (∑ i, m i) = ∑ U ∈ F, weight U from sum_fiberwise F c weight] at hc
  exact hc

open Classical in
/-- For any finite classification of supports in a family F of split
supports of total weight at least half the full weight, the square of
`splitMass` is bounded by four times the number of classes times the
sum of the distinct matching pair weight and the diagonal correction. -/
theorem class_pairs {p T : ℕ} {F : Finset (Finset ℕ)} (c : Finset ℕ → C)
    (hf : F ⊆ (splitPrimes p T).powerset) (hm : splitMass p T / 2 ≤ ∑ U ∈ F, weight U) :
    splitMass p T ^ 2 ≤ 4 * Fintype.card C *
      ((∑ z ∈ F ×ˢ F with c z.1 = c z.2 ∧ z.1 ≠ z.2, weight z.1 * weight z.2) +
        correction) := by
  classical
  have hs := same_class F c
  have hd : ∑ z ∈ F ×ˢ F with z.1 = z.2, weight z.1 * weight z.2 ≤ correction := by
    rw [sum_filter, sum_product]
    refine le_trans (le_of_eq ?_) (diagonal_bound hf)
    refine sum_congr rfl fun U hu => ?_
    simpa [sq] using sum_ite_eq_of_mem F U (fun V => weight U * weight V) hu
  have he : ∑ z ∈ F ×ˢ F with c z.1 = c z.2, weight z.1 * weight z.2 =
      (∑ z ∈ F ×ˢ F with c z.1 = c z.2 ∧ z.1 ≠ z.2, weight z.1 * weight z.2) +
      ∑ z ∈ F ×ˢ F with z.1 = z.2, weight z.1 * weight z.2 := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z.1 = z.2 <;> simp [h]
  rw [he] at hs
  have h0 : 0 ≤ splitMass p T := prod_nonneg fun _ _ => by positivity
  have hsq := pow_le_pow_left₀ (div_nonneg h0 (by norm_num)) hm 2
  linarith only [hsq, hs, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (Fintype.card C))]

end MathlibExt.NumberTheory.SquarefullSums
