/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.QHypergeometricTerm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Tests for q-hypergeometric and q-proper hypergeometric terms -/

open Finset Polynomial MathlibExt MetaMathlibExt

section Symbol

example : qPochhammerInt (3 : ℚ) 2 2 = (1 - 3) * (1 - 3 * 2) := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, qPochhammerInt_natCast]
  norm_num [prod_range_succ]

-- `(3; 2)_{-2} = 1 / ((1 - 3/2) (1 - 3/4))`.
example : qPochhammerInt (3 : ℚ) 2 (-2) = 1 / ((1 - 3 / 2) * (1 - 3 / 4)) := by
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, qPochhammerInt_neg_natCast]
  norm_num [prod_range_succ]

example : (qPochhammerInt (2 : ℚ) 2 (-3))⁻¹ = 0 :=
  inv_qPochhammerInt_self_neg two_ne_zero (m := 3) (by simp)

end Symbol

-- The definitions apply to an indeterminate over a field.
example (k : Type*) [Field k] [CharZero k] (k₀ : ℤ) :
    IsQHypergeometricTerm (RatFunc.X_ne_zero (K := k)) not_isOfFinOrder_ratFunc_X
      (0 : Set.Ici k₀ → RatFunc k) :=
  ⟨0, 1, one_ne_zero, ⟨k₀, Set.self_mem_Ici⟩, by simp⟩

private theorem not_isOfFinOrder_two : ¬ IsOfFinOrder (2 : ℚ) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  exact (one_lt_pow₀ (one_lt_two (α := ℚ)) hn.ne').ne' h

-- They also apply to a scalar: `2 ^ (k ^ 2)` has the ratio `2 (2 ^ k) ^ 2`.
example : IsQHypergeometricTerm two_ne_zero not_isOfFinOrder_two
    (fun k : Set.Ici (0 : ℤ) ↦ (2 : ℚ) ^ (k.val ^ 2)) := by
  refine ⟨C 2 * X ^ 2, 1, one_ne_zero, ⟨0, Set.self_mem_Ici⟩, fun k _ _ ↦ ?_⟩
  beta_reduce
  rw [show (k.val + 1) ^ 2 = 1 + k.val * 2 + k.val ^ 2 by ring, zpow_add₀ two_ne_zero,
    zpow_add₀ two_ne_zero, zpow_mul]
  simp

variable {K : Type*} [Field K] [CharZero K] {q : K} (hq₀ : q ≠ 0) (hq : ¬ IsOfFinOrder q)

include hq₀ hq

-- `t(k) = (q; q)_k` satisfies `t(k+1) = (1 - q q ^ k) t(k)`.
example : IsQHypergeometricTerm hq₀ hq
    (fun k : Set.Ici (0 : ℤ) ↦ qPochhammerInt q q k.val) := by
  refine ⟨1 - C q * X, 1, one_ne_zero, ⟨0, Set.self_mem_Ici⟩, ?_⟩
  rintro ⟨k, hk⟩ - -
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have h := prod_range_succ (fun j ↦ 1 - q * q ^ j) k
  rw [← qPochhammerInt_natCast, ← qPochhammerInt_natCast, Nat.cast_succ] at h
  simp only [eval_one, one_mul, eval_sub, eval_mul, eval_C, eval_X, zpow_natCast, h]
  exact mul_comm _ _

-- A sequence that vanishes exactly at the odd indices is not `q`-hypergeometric.
private theorem not_isQHypergeometricTerm_even (k₀ : ℤ) : ¬ IsQHypergeometricTerm hq₀ hq
    (fun k : Set.Ici k₀ ↦ if Even k.val then (1 : K) else 0) := by
  rw [isQHypergeometricTerm_iff]
  rintro ⟨p, s, N, h⟩
  obtain ⟨k, hk, hodd⟩ : ∃ k ≥ N, ¬ Even k.val := by
    by_cases hN : Even N.val
    · exact ⟨⟨N.val + 1, Int.le_add_one N.property⟩, Subtype.mk_le_mk.2 (Int.le_add_one le_rfl),
        by simpa [Int.even_add_one] using hN⟩
    · exact ⟨N, le_rfl, hN⟩
  obtain ⟨h₁, h₂⟩ := h k hk
  simp [hodd, h₁] at h₂

-- Hence neither is every function of two variables `q`-proper.
example : ¬ IsQProperTerm hq₀ hq
    (fun x : (Set.univ : Set (ℤ × ℤ)) ↦ if Even x.val.2 then (1 : K) else 0) := fun h ↦
  not_isQHypergeometricTerm_even hq₀ hq 0 (h.isQHypergeometricTerm_right 0 fun _ ↦ Set.mem_univ _)

-- `q ^ (n k + k ^ 2)`, with `μ = ν = 1`.
example : IsQProperTerm hq₀ hq
    (fun x : (Set.univ : Set (ℤ × ℤ)) ↦ q ^ (x.val.1 * x.val.2 + x.val.2 ^ 2)) := by
  refine ⟨1, 0, 0, ![], ![], ![], ![], ![], ![], ![], ![], 0, 1, 2, 1, fun n k _ ↦
    ⟨nofun, nofun, n * k + k ^ 2, by ring, by simp⟩⟩

-- Half-integers `λ` and `ν` are allowed where the exponent is an integer: here
-- `q ^ ((n ^ 2 + k ^ 2) / 2)` for `n` and `k` of the same parity.
example : IsQProperTerm hq₀ hq
    (fun x : {x : ℤ × ℤ | Even (x.1 + x.2)} ↦ q ^ ((x.val.1 ^ 2 + x.val.2 ^ 2) / 2)) := by
  refine ⟨1, 0, 0, ![], ![], ![], ![], ![], ![], ![], ![], 1, 0, 1, 1, fun n k hnk ↦
    ⟨nofun, nofun, (n ^ 2 + k ^ 2) / 2, ?_, by simp⟩⟩
  have h : Even (n ^ 2 + k ^ 2) := by
    simpa [Int.even_add, Int.even_pow] using (show Even (n + k) from hnk)
  rw [Int.mul_ediv_cancel' h.two_dvd]
  ring

-- `q ^ (k (k - 1) / 2) = (-1; q)_{-k} (-q; q)_k q ^ (-k)` for every integer `k`.
example : IsQProperTerm hq₀ hq
    (fun x : (Set.univ : Set (ℤ × ℤ)) ↦ q ^ (x.val.2 * (x.val.2 - 1) / 2)) := by
  have hneg (j : ℕ) : 1 + q ^ j ≠ 0 := fun h ↦ by
    obtain rfl | hj := j.eq_zero_or_pos
    · norm_num at h
    · exact hq <| isOfFinOrder_iff_pow_eq_one.2
        ⟨j * 2, by omega, by rw [pow_mul, eq_neg_of_add_eq_zero_right h]; ring⟩
  have hsum (m : ℕ) : 2 * ((∑ j ∈ range m, j : ℕ) : ℤ) = m * (m - 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      push_cast at ih ⊢
      linear_combination ih
  refine ⟨1, 2, 0, ![-1, -Units.mk0 q hq₀], ![], 0, ![-1, 1], 0, ![], ![], ![], 0, 0, 0,
    (Units.mk0 q hq₀)⁻¹, fun n k _ ↦ ⟨?_, nofun, 0, by simp, ?_⟩⟩
  · refine Fin.forall_fin_two.2 ⟨fun j _ h ↦ hneg (j + 1) ?_, fun j _ h ↦ hneg j ?_⟩
    · simp [← h]
    · have h' : q * (1 + q ^ j) = 0 := by simp [mul_add, ← pow_succ', ← h]
      exact (mul_eq_zero.1 h').resolve_left hq₀
  · beta_reduce
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · have h : qPochhammerInt (-1) q (-m) * qPochhammerInt (-q) q m = ∏ j ∈ range m, q ^ j * q := by
        rw [qPochhammerInt_neg_natCast, qPochhammerInt_natCast, ← prod_inv_distrib,
          ← prod_mul_distrib]
        refine prod_congr rfl fun j _ ↦ ?_
        have := hneg (j + 1)
        rw [show 1 - -1 / q ^ (j + 1) = (1 + q ^ (j + 1)) / q ^ (j + 1) by field_simp; ring,
          inv_div]
        field_simp
        ring
      rw [← hsum m, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast, ← prod_pow_eq_pow_sum]
      rw [prod_mul_distrib, prod_const, card_range] at h
      simp [Fin.prod_univ_two, h, hq₀]
    · have h : qPochhammerInt (-1) q m * qPochhammerInt (-q) q (-m) = ∏ j ∈ range m, q ^ j := by
        rw [qPochhammerInt_neg_natCast, qPochhammerInt_natCast, ← prod_inv_distrib,
          ← prod_mul_distrib]
        refine prod_congr rfl fun j _ ↦ ?_
        have := hneg j
        rw [show 1 - -q / q ^ (j + 1) = (1 + q ^ j) / q ^ j by field_simp; ring, inv_div]
        field_simp
        ring
      rw [show -(m : ℤ) * (-m - 1) = 2 * ((∑ j ∈ range m, j : ℕ) + m) by linear_combination -hsum m,
        Int.mul_ediv_cancel_left _ two_ne_zero, zpow_add₀ hq₀, zpow_natCast, zpow_natCast,
        ← prod_pow_eq_pow_sum]
      simp [Fin.prod_univ_two, h]

-- The Gaussian binomial coefficient, extended by zero, for `n ≥ 0` and every integer `k`: here
-- `1 / (q; q)_k` and `1 / (q; q)_{n-k}` vanish outside `0 ≤ k ≤ n`.
example : IsQProperTerm hq₀ hq (fun x : {x : ℤ × ℤ | 0 ≤ x.1} ↦
    if 0 ≤ x.val.2 then gaussBinom q x.val.1.toNat x.val.2.toNat else 0) := by
  have hpow (j : ℕ) : q * q ^ j ≠ 1 := fun h ↦ hq <| isOfFinOrder_iff_pow_eq_one.2
    ⟨j + 1, j.succ_pos, by rw [pow_succ', h]⟩
  have hfin (m : ℕ) : qPochFin q m ≠ 0 := prod_ne_zero_iff.2 fun j _ ↦ by
    simpa [pow_succ', sub_eq_zero] using (hpow j).symm
  have hneg {m : ℕ} (hm : 0 < m) : qPochhammerInt q q (-m) = 0 :=
    inv_eq_zero.1 (inv_qPochhammerInt_self_neg hq₀ hm)
  refine ⟨1, 1, 2, ![Units.mk0 q hq₀], ![Units.mk0 q hq₀, Units.mk0 q hq₀], ![1], ![0], ![0],
    ![0, 1], ![1, -1], ![0, 0], 0, 0, 0, 1, fun n k hn ↦ ⟨?_, ?_, 0, by simp, ?_⟩⟩
  · intro i j hj
    have : 0 ≤ n := hn
    simp [Fin.fin_one_eq_zero i] at hj
    omega
  · exact Fin.forall_fin_two.2 ⟨fun j _ ↦ hpow j, fun j _ ↦ hpow j⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n from hn)
    obtain hk | hk := le_or_gt 0 k
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      obtain hk | hk := le_or_gt k n
      · have h := gaussBinom_mul_qPochFin_mul_qPochFin q n k hk
        have h' : (n : ℤ) + -k = (n - k : ℕ) := by omega
        simp [h', qPochhammerInt_self_natCast]
        rw [eq_div_iff (mul_ne_zero (hfin k) (hfin _)), ← mul_assoc, h]
      · have h' : (n : ℤ) + -k = -(k - n : ℕ) := by omega
        simp [h', hneg (Nat.sub_pos_of_lt hk), gaussBinom_eq_zero_of_lt q n k hk]
    · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ k = -m := ⟨k.natAbs, by omega, by omega⟩
      simp [hneg hm, hm.ne']
