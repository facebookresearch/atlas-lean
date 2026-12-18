/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Star.Real

/-!
# A reciprocal-sum inequality

For `n ≥ 2` positive reals `a i`, `∑_j (n - 1) / (∑_{i ≠ j} a i) ≤ ∑_i 1 / a i` (each term is bounded by the
harmonic-mean inequality applied to the `n - 1` summands).

## Main declarations

* `sum_div_sum_erase_le_sum_one_div`
-/

@[expose] public section

open Finset BigOperators Real

/-- For `n ≥ 2` and positive `a i`, `∑ j, (n - 1) / ∑_{i ≠ j} a i ≤ ∑ i, 1 / a i`. -/
theorem sum_div_sum_erase_le_sum_one_div {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∑ j : Fin n, ((n : ℝ) - 1) / (∑ i ∈ (Finset.univ : Finset (Fin n)).erase j, a i) ≤
    ∑ i : Fin n, 1 / a i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn1_eq : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by omega))]
    simp
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have herase_nonempty : ∀ j : Fin n, ((Finset.univ : Finset (Fin n)).erase j).Nonempty := by
    intro j
    rw [Finset.erase_nonempty (Finset.mem_univ j)]
    exact Finset.univ_nontrivial
  have hcard : ∀ j : Fin n, ((Finset.univ : Finset (Fin n)).erase j).card = n - 1 := by
    intro j; simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hsum_pos : ∀ j : Fin n, (0 : ℝ) < ∑ i ∈ (Finset.univ : Finset (Fin n)).erase j, a i := by
    intro j
    exact Finset.sum_pos (fun i _ => ha i) (herase_nonempty j)
  have hcs_key : ∀ j : Fin n,
      ((n : ℝ) - 1) ^ 2 ≤ (∑ i ∈ (univ : Finset (Fin n)).erase j, a i) *
        (∑ i ∈ (univ : Finset (Fin n)).erase j, 1 / a i) := by
    intro j
    set s := (univ : Finset (Fin n)).erase j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (1 / a i))
    have hlhs : ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (1 / a i) = ↑(n - 1 : ℕ) := by
      have h1 : ∀ i ∈ s, Real.sqrt (a i) * Real.sqrt (1 / a i) = 1 := by
        intro i hi
        rw [← Real.sqrt_mul (le_of_lt (ha i)), one_div, mul_inv_cancel₀ (ne_of_gt (ha i))]
        exact Real.sqrt_one
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard j]
      simp
    have hrhs1 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i := by
      congr 1; ext i
      rw [sq_sqrt (le_of_lt (ha i))]
    have hrhs2 : ∑ i ∈ s, Real.sqrt (1 / a i) ^ 2 = ∑ i ∈ s, 1 / a i := by
      congr 1; ext i
      rw [sq_sqrt (le_of_lt (div_pos one_pos (ha i)))]
    rw [hlhs, hrhs1, hrhs2] at hcs
    rw [hn1_eq]
    exact_mod_cast hcs
  have hstep1 : ∀ j : Fin n, ((n : ℝ) - 1) / (∑ i ∈ (univ : Finset (Fin n)).erase j, a i) ≤
      (∑ i ∈ (univ : Finset (Fin n)).erase j, 1 / a i) / ((n : ℝ) - 1) := by
    intro j
    rw [div_le_div_iff₀ (hsum_pos j) hn_pos]
    have h := hcs_key j
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  calc ∑ j : Fin n, ((n : ℝ) - 1) / (∑ i ∈ univ.erase j, a i)
      ≤ ∑ j : Fin n, (∑ i ∈ univ.erase j, 1 / a i) / ((n : ℝ) - 1) := by
        exact Finset.sum_le_sum (fun j _ => hstep1 j)
    _ = (∑ j : Fin n, ∑ i ∈ univ.erase j, (1 / a i)) / ((n : ℝ) - 1) := by
        rw [Finset.sum_div]
    _ = (((n : ℝ) - 1) * ∑ i : Fin n, 1 / a i) / ((n : ℝ) - 1) := by
        congr 1
        have hsplit : ∀ j : Fin n, ∑ i ∈ (univ : Finset (Fin n)).erase j, (1 / a i) =
            ∑ i : Fin n, 1 / a i - 1 / a j := by
          intro j
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
          ring
        simp_rw [hsplit]
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = ∑ i : Fin n, 1 / a i := by
        rw [mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
