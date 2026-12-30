/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BalancingRepdigit
import MathlibExt.NumberTheory.BalancingRepdigitBalancingNumConcatThreeRepdigits
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balancing numbers that are concatenations of two repdigits

The leading and trailing blocks give a sparse decimal expression for nine times a
balancing number. We bound the index for such expressions with signed coefficients,
then check the remaining indices by counting runs of equal digits.
-/

namespace MetaMathlibExt

open balancingNum_concatThreeRepdigits

namespace balancingNum_concatTwoRepdigits

private theorem leading_length {k d u v : ℕ} {b c : ℤ} (hk : 1 ≤ k) (hkM : k ≤ M0)
    (hd : 1 ≤ d) (hd' : d ≤ 9) (hv : 1 ≤ v) (hb : b.natAbs ≤ 9) (hc : c.natAbs ≤ 9)
    (h : 9 * balancingNum k = d * (10 : ℤ) ^ (u + v) + b * 10 ^ v + c) :
    u ≤ 52 := by
  by_cases hu : 2 ≤ u
  · apply reduce_R1 d hd hd' k (u + v) u hkM hu
    have hR : 9 * (balancingNum k : ℝ) =
        d * (10 : ℝ) ^ (u + v) + b * 10 ^ v + c := by exact_mod_cast h
    have hb' : |(b : ℝ)| ≤ 9 := by exact_mod_cast (show |b| ≤ (9 : ℤ) by rw [abs_le]; omega)
    have hc' : |(c : ℝ)| ≤ 9 := by exact_mod_cast (show |c| ≤ (9 : ℤ) by rw [abs_le]; omega)
    have htail := abs_mul_pow_le hb' v
    have hpow : (10 : ℝ) ≤ 10 ^ v := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) hv
    have herr : |9 * Real.sqrt 2 / 8 * alp ^ k - d * 10 ^ (u + v)| ≤ 11 * 10 ^ v := by
      rw [nine_mul_add, hR]
      rw [abs_le] at htail hc' ⊢
      constructor <;> linarith [t_pos k, t_lt k hk]
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hpos : (0 : ℝ) < d * 10 ^ (u + v) := by positivity
    rw [← div_self hpos.ne', ← sub_div, abs_div, abs_of_pos hpos,
      div_le_div_iff₀ hpos (by positivity)]
    calc
      _ ≤ 11 * 10 ^ v * 10 ^ u := mul_le_mul_of_nonneg_right herr (by positivity)
      _ = 11 * (1 * 10 ^ (u + v)) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr
  · omega

end balancingNum_concatTwoRepdigits

open balancingNum_concatTwoRepdigits in
/-- Let $k,d,u,v$ be natural numbers with $k,v \ge 1$ and $1 \le d \le 9$, and let $b,c$
be integers of absolute value at most nine. If $B_k < 10^{u+v}$ and
$9B_k = d 10^{u+v} + b 10^v + c$, then $k < 2^{160}$. Moreover, either $k \le 503$
or $2^{200}$ divides $9B_k - c$. -/
public theorem balancingNum_index_bound_of_decimal {k d u v : ℕ} {b c : ℤ} (hk : 1 ≤ k)
    (hd : 1 ≤ d) (hd' : d ≤ 9) (hv : 1 ≤ v) (hb : b.natAbs ≤ 9) (hc : c.natAbs ≤ 9)
    (hB : balancingNum k < (10 : ℤ) ^ (u + v))
    (h : 9 * balancingNum k = d * (10 : ℤ) ^ (u + v) + b * 10 ^ v + c) :
    k < 2 ^ 160 ∧ (k ≤ 503 ∨ (2 : ℤ) ^ 200 ∣ 9 * balancingNum k - c) := by
  have hsize : k ≤ 2 * (u + v) + 1 := by
    by_contra! hlarge
    have hlt : (balancingNum k : ℝ) < 10 ^ (u + v) := by exact_mod_cast hB
    apply hlt.not_ge
    calc
      (10 : ℝ) ^ (u + v) ≤ (alp ^ 2) ^ (u + v) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [alp_gt, sq_nonneg (alp - 5)]) _
      _ = alp ^ (2 * (u + v)) := (pow_mul _ _ _).symm
      _ ≤ alp ^ (k - 1) := pow_le_pow_right₀ (by linarith [alp_gt]) (by omega)
      _ ≤ _ := alp_pow_pred_le k hk
  have hbound : k < 2 ^ 160 := by
    by_contra! hlarge
    apply index_of_suffixes (x := u) (y := 0) (z := v) hlarge (by omega)
      0 b c (by decide) hb hc
    exact ⟨d, by simpa using h⟩
  refine ⟨hbound, ?_⟩
  by_cases hlarge : 200 ≤ v
  · have hdiv : (2 : ℤ) ^ 200 ∣ 10 ^ v :=
      (pow_dvd_pow _ hlarge).trans (pow_dvd_pow_of_dvd (by norm_num) v)
    exact Or.inr (hdiv.trans ⟨(d : ℤ) * 10 ^ u + b, by rw [h, pow_add]; ring⟩)
  · have hu := leading_length hk (hbound.le.trans (by unfold M0; norm_num)) hd hd' hv hb hc h
    exact Or.inl (by omega)

namespace balancingNum_concatTwoRepdigits

private theorem runs_eq_two {n : ℕ} (h : IsConcatTwoRepdigits n) : runs n = 2 := by
  obtain ⟨d, e, u, v, hd, hd', he, hu, hv, hne, heq⟩ := h
  rw [mul_pow_sub_one, mul_pow_sub_one] at heq
  have hn : n = rep e v + 10 ^ v * (rep d u + 10 ^ u * 0) := by
    have : 9 * n = 9 * (rep e v + 10 ^ v * (rep d u + 10 ^ u * 0)) := by rw [heq]; ring
    omega
  have hrep := le_rep hd u
  have hlen : u + v ≤ n := by
    have : v < 10 ^ v := Nat.lt_pow_self (by decide)
    rw [hn]
    nlinarith
  have htail := runsAux_block e 10 (rep d u + 10 ^ u * 0) he (Or.inr (by omega)) hv
    (show v ≤ n by omega)
  rw [← hn] at htail
  rw [runs, htail, runsAux_block d e 0 hd' (Or.inl (by omega)) hu (by omega), runsAux_zero]
  simp [hne, show e ≠ 10 by omega]

/-- Check the next `n` recurrence terms starting at index `k` with consecutive values `x,y`.
Only index three may have two runs. -/
private def checkTwo : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | n + 1, k, x, y => (runs x.toNat != 2 || k == 3) && checkTwo n (k + 1) y (6 * y - x)

private theorem of_checkTwo :
    ∀ n k, checkTwo n k (balancingNum k) (balancingNum (k + 1)) = true →
      ∀ j, k ≤ j → j < k + n → runs (balancingNum j).toNat = 2 → j = 3
  | 0, k, _, j, hj, hj', _ => by omega
  | n + 1, k, h, j, hj, hj', hr => by
    have step : 6 * balancingNum (k + 1) - balancingNum k = balancingNum (k + 2) := rfl
    simp only [checkTwo, step, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact h.1.resolve_left (not_not.mpr hr)
    · exact of_checkTwo n (k + 1) h.2 j hlt (by omega) hr

private theorem checkTwo_eq : checkTwo 504 0 0 1 = true := by decide +kernel

end balancingNum_concatTwoRepdigits

open balancingNum_concatTwoRepdigits in
/-- **Balancing numbers that are concatenations of two repdigits.** For every natural number $k$,
if the balancing number $B_k$ is a concatenation of two repdigits, then $B_k = 35$.

Source: Mohapatra, Bhoi and Panda, *Balancing and Lucas-Balancing Numbers as the Difference of Two
Repdigits*, INTEGERS 25 (2025), Article A15, Lemma 3 (`integers-2025-A15-lem-3`). -/
public theorem balancingNum_concatTwoRepdigits (k : ℕ)
    (h : IsConcatTwoRepdigits (balancingNum k).toNat) :
    balancingNum k = 35 := by
  have hr := runs_eq_two h
  have hk : 1 ≤ k := by
    cases k with
    | zero => exact absurd hr (by decide)
    | succ => omega
  obtain ⟨d, e, u, v, hd, hd', he, _, hv, _, heq⟩ := h
  have hZ : 9 * balancingNum k =
      d * ((10 : ℤ) ^ u - 1) * 10 ^ v + e * (10 ^ v - 1) := by
    have hp (i : ℕ) : 1 ≤ 10 ^ i := Nat.one_le_pow _ _ (by decide)
    have hcast := congrArg (Nat.cast : ℕ → ℤ) heq
    push_cast [Nat.cast_sub (hp u), Nat.cast_sub (hp v)] at hcast
    rwa [Int.toNat_of_nonneg (balancingNum_nonneg k)] at hcast
  have hB : balancingNum k < (10 : ℤ) ^ (u + v) := by
    have hp (n : ℕ) : (1 : ℤ) ≤ 10 ^ n := one_le_pow₀ (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (d : ℤ) ≤ 9 by omega) (sub_nonneg.mpr (hp u)))
      (show (0 : ℤ) ≤ 10 ^ v by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show (e : ℤ) ≤ 9 by omega) (sub_nonneg.mpr (hp v))
    rw [pow_add]
    linarith
  obtain ⟨hbound, hsmall⟩ := balancingNum_index_bound_of_decimal
    (b := (e : ℤ) - d) (c := -(e : ℤ)) hk hd hd' hv (by omega) (by omega) hB
    (by rw [hZ, pow_add]; ring)
  have hk' : k ≤ 503 := hsmall.resolve_right fun hdiv =>
    caseA k e he hk (hbound.trans (by norm_num)) (by simpa using hdiv)
  have hk3 := of_checkTwo 504 0 checkTwo_eq k (Nat.zero_le k) (by omega) hr
  rw [hk3, balancingNum_three]

end MetaMathlibExt
