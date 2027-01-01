/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialLaw

import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The lower tail of the binomial distribution
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- For `s < m`, consecutive binomial weights satisfy the cross-multiplied recurrence with factors
`(s + 1) (1 - p)` and `(m - s) p`, respectively on the later and earlier terms. -/
theorem binW_succ {m s : ℕ} (hs : s < m) (p : ℝ) :
    binW m p (s + 1) * ((s + 1) * (1 - p)) = binW m p s * ((m - s) * p) := by
  have h1 := Nat.choose_succ_right_eq m s
  have h2 : (m.choose (s + 1) : ℝ) * (s + 1) = m.choose s * (m - s) := by
    have h3 : ((m.choose (s + 1) * (s + 1) : ℕ) : ℝ) = ((m.choose s * (m - s) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub hs.le] at h3
    exact h3
  have h3 : (1 - p) ^ (m - s) = (1 - p) ^ (m - (s + 1)) * (1 - p) := by
    rw [← pow_succ]; congr 1; omega
  unfold binW
  rw [h3, pow_succ]
  linear_combination (p ^ s * p * (1 - p) ^ (m - (s + 1)) * (1 - p)) * h2

/-- The binomial weight at an index greater than the number of trials is zero. -/
theorem binW_eq_zero {m s : ℕ} (hs : m < s) (p : ℝ) : binW m p s = 0 := by
  unfold binW; rw [Nat.choose_eq_zero_of_lt hs]; simp

/-- The binomial weights from `0` through `m` sum to one for every real `p`. -/
theorem sum_binW (m : ℕ) (p : ℝ) : ∑ i ∈ range (m + 1), binW m p i = 1 := by
  have h1 := add_pow p (1 - p) m
  rw [add_sub_cancel, one_pow] at h1
  rw [h1]
  refine sum_congr rfl fun i _ => ?_
  unfold binW; ring

/-- For `0 ≤ p < 1` and `s + 1 ≤ (m + 1) p`, the binomial weight at `s` is at most the next weight.
-/
theorem binW_le_succ {m s : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hs : (s : ℝ) + 1 ≤ (m + 1) * p) :
    binW m p s ≤ binW m p (s + 1) := by
  have hsm : s < m := by
    have : (s : ℝ) + 1 < m + 1 := by nlinarith
    exact_mod_cast (by linarith : (s : ℝ) < m)
  have h2 := binW_succ hsm p
  have h3 : 0 < ((s : ℝ) + 1) * (1 - p) := mul_pos (by positivity) (by linarith)
  have h4 : ((s : ℝ) + 1) * (1 - p) ≤ (m - s) * p := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (binW_nonneg h0 h1.le (m := m) s)
  rw [← h2] at h5
  exact le_of_mul_le_mul_right h5 h3

/-- For `0 ≤ p < 1` and `(m + 1) p ≤ s + 1`, the binomial weight at `s + 1` is at most that at `s`.
-/
theorem binW_succ_le {m s : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hs : (m + 1) * p ≤ (s : ℝ) + 1) :
    binW m p (s + 1) ≤ binW m p s := by
  rcases Nat.lt_or_ge s m with hsm | hsm
  · have h2 := binW_succ hsm p
    have h3 : 0 < ((s : ℝ) + 1) * (1 - p) := mul_pos (by positivity) (by linarith)
    have h4 : ((m : ℝ) - s) * p ≤ (s + 1) * (1 - p) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (binW_nonneg h0 h1.le (m := m) s)
    rw [← h2] at h5
    exact le_of_mul_le_mul_right h5 h3
  · rw [binW_eq_zero (by omega)]
    exact binW_nonneg h0 h1.le s

/-- For `0 ≤ p ≤ 1`, `M ≥ pm` and `0 < s ≤ 2M`, the binomial weight at distance at least `s` from
`pm` is at most `2 exp (-s² / (4M))`. -/
theorem sum_binW_deviation {m : ℕ} {p M s : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hM0 : 0 < M)
    (hM : p * m ≤ M) (hs0 : 0 < s) (hs : s ≤ 2 * M) :
    ∑ i ∈ range (m + 1), (if s ≤ |(i : ℝ) - p * m| then binW m p i else 0) ≤
      2 * Real.exp (-(s ^ 2 / (4 * M))) := by
  have h2 := pr_card_deviation (E := (univ : Finset (Fin m))) (T := univ) Subset.rfl h0 h1 hM0
    (by rw [card_univ, Fintype.card_fin]; exact hM) hs0 hs
  refine le_trans (le_of_eq ?_) h2
  rw [pr_eq_ex]
  have h3 := ex_card_eq (univ : Finset (Fin m)) p fun i => if s ≤ |(i : ℝ) - p * m| then 1 else 0
  rw [card_univ, Fintype.card_fin] at h3
  refine Eq.trans ?_ (h3.symm.trans (ex_congr fun S _ => ?_))
  · refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · rw [inter_univ, card_univ, Fintype.card_fin]

/-- The cumulative binomial weight is nonnegative for `0 ≤ p ≤ 1`. -/
theorem binC_mono_nonneg {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) : 0 ≤ binC m p t :=
  sum_nonneg fun i _ => by split_ifs <;> [exact binW_nonneg h0 h1 i; exact le_rfl]

/-- Increasing the cutoff by one adds the binomial weight at the new cutoff. -/
theorem binC_succ {m : ℕ} {p : ℝ} (t : ℕ) : binC m p (t + 1) = binC m p t + binW m p (t + 1) := by
  unfold binC
  have h1 : ∀ i ∈ range (m + 1), (if i ≤ t + 1 then binW m p i else 0) =
      (if i ≤ t then binW m p i else 0) + if i = t + 1 then binW m p i else 0 := by
    intro i _
    by_cases h2 : i ≤ t
    · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
    · by_cases h3 : i = t + 1
      · rw [ite_eq_right h2, ite_eq_left (by omega), ite_eq_left h3, zero_add]
      · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right h3, zero_add]
  rw [sum_congr rfl h1, sum_add_distrib]
  congr 1
  rw [sum_ite_eq' (range (m + 1)) (t + 1) fun i => binW m p i]
  by_cases h2 : t + 1 ∈ range (m + 1)
  · rw [ite_eq_left h2]
  · rw [ite_eq_right h2, binW_eq_zero (by rw [mem_range] at h2; omega)]

/-- For `0 ≤ p ≤ 1`, the cumulative binomial weight is nondecreasing in its cutoff. -/
theorem binC_mono {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : Monotone (binC m p) :=
  monotone_nat_of_le_succ fun t => by
    rw [binC_succ]; linarith [binW_nonneg h0 h1 (m := m) (t + 1)]

/-- For `0 ≤ p ≤ 1`, each binomial weight is at most the cumulative weight through its index. -/
theorem binW_le_binC {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) :
    binW m p t ≤ binC m p t := by
  rcases t with _ | t
  · unfold binC
    simp
  · rw [binC_succ]; linarith [binC_mono_nonneg h0 h1 (m := m) t]

/-- The cumulative weight through `m` for `m` trials is one for every real `p`. -/
theorem binC_self (m : ℕ) (p : ℝ) : binC m p m = 1 := by
  unfold binC
  rw [← sum_binW m p]
  exact sum_congr rfl fun i hi => ite_eq_left (by rw [mem_range] at hi; omega)

/-- For `0 ≤ p ≤ 1`, the sum of `J ≤ t + 1` consecutive binomial weights ending at `t` is at most
the cumulative weight through `t`. -/
theorem sum_binW_le_binC {m t : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∀ J : ℕ, J ≤ t + 1 → ∑ j ∈ range J, binW m p (t - j) ≤ binC m p t := by
  intro J
  induction J generalizing t with
  | zero => intro _; simpa using binC_mono_nonneg h0 h1 t
  | succ J ih =>
    intro hJ
    rw [sum_range_succ']
    rcases t with _ | t
    · obtain rfl : J = 0 := by omega
      simpa using binW_le_binC h0 h1 0
    · have h2 := ih (t := t) (by omega)
      rw [binC_succ]
      have h3 : ∑ j ∈ range J, binW m p (t + 1 - (j + 1)) = ∑ j ∈ range J, binW m p (t - j) :=
        sum_congr rfl fun j _ => by congr 1; omega
      rw [h3, Nat.sub_zero]
      linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
