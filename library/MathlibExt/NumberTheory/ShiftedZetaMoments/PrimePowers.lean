/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Prime.Int

/-!
# Separating the first two powers of each prime

For a function supported on prime powers up to `N`, index its sum by prime and exponent.
A bound by a constant times the inverse square root of the index gives a uniform estimate
for the part with exponents at least three.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

/-- If `f` vanishes except on prime powers at most `N`, its sum from one to `N` is the
sum over primes up to `N` and powers from one through `2 + N`, with the first two powers
separated. This uses `Finset.sum_bij_ne_zero` and `Nat.Prime.pow_inj'`. -/
theorem sum_prime_powers {K : Type*} [AddCommMonoid K] (N : ℕ) (f : ℕ → K)
    (hf : ∀ n, f n ≠ 0 → n ∈ Icc 1 N ∧ IsPrimePow n) :
    ∑ n ∈ Icc 1 N, f n =
      ∑ p ∈ N.primesLE, (f p + f (p ^ 2) + ∑ k ∈ range N, f (p ^ (3 + k))) := by
  let S := N.primesLE ×ˢ range (2 + N)
  let g (i : ℕ × ℕ) := i.1 ^ (i.2 + 1)
  have he : ∑ i ∈ S, f (g i) = ∑ n ∈ Icc 1 N, f n := by
    refine sum_bij_ne_zero (fun i _ _ => g i) (fun i _ h => (hf _ h).1) ?_ ?_
      (fun _ _ _ => rfl)
    · rintro ⟨p, j⟩ hp _ ⟨q, k⟩ hq _ h
      have a := Nat.prime_of_mem_primesLE (mem_product.mp hp).1
      have b := Nat.prime_of_mem_primesLE (mem_product.mp hq).1
      obtain ⟨he, hj⟩ := Nat.Prime.pow_inj' a b (Nat.succ_ne_zero j) (Nat.succ_ne_zero k) h
      exact Prod.ext he (Nat.succ.inj hj)
    · intro n hn h
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (hf n h).2
      have he := (mem_Icc.mp hn).2
      have ha : p ≤ N := (Nat.le_of_dvd (pow_pos hp.pos k) (dvd_pow_self p hk.ne')).trans he
      have hb : k < N := (Nat.lt_pow_self hp.one_lt).trans_le he
      have hg : g (p, k - 1) = p ^ k := by simp [g, Nat.sub_add_cancel hk]
      exact ⟨(p, k - 1), mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨ha, hp⟩,
        mem_range.mpr (by omega)⟩, by rwa [hg], hg⟩
  rw [← he, sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_range_add]
  simp only [g, sum_range_succ, sum_range_zero, zero_add, pow_one]
  congr 1
  exact sum_congr rfl fun k _ => by rw [show 2 + k + 1 = 3 + k by omega]

private lemma geometric_tail {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ k ∈ range N, 1 / Real.sqrt ((p ^ (3 + k) : ℕ) : ℝ) ≤
      4 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
  let x := Real.sqrt p
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx : 4 / 3 ≤ x := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hx' : 0 < x := by linarith
  have hr : x⁻¹ ≤ 3 / 4 := (inv_le_iff_one_le_mul₀ hx').mpr (by linarith)
  have h := (summable_geometric_of_lt_one (by positivity) (show x⁻¹ < 1 by linarith)).sum_le_tsum
    (range N) (fun i _ => by positivity)
  rw [tsum_geometric_of_lt_one (by positivity) (by linarith)] at h
  have hu : (1 - x⁻¹)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x⁻¹)).mpr
    (by linarith)
  have ha : (p : ℝ) ^ (3 / 2 : ℝ) = x ^ 3 := by
    unfold x
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [ha, mul_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.trans hu)
    (by positivity : 0 ≤ 1 / x ^ 3))
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he : Real.sqrt ((p ^ (3 + k) : ℕ) : ℝ) = x ^ (3 + k) := by
    unfold x
    rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast (by positivity), mul_comm, Real.rpow_natCast_mul (by positivity)]
  rw [he, pow_add, one_div, mul_inv, one_div, inv_pow]

/-- For a function on the naturals with norm bounded by `B / √n` at positive indices
and `B ≥ 0`, the norm of the sum of powers of primes up to `N` with exponents from three
through `N + 2` is at most `4 B` times the sum of the inverse three-halves powers. -/
theorem prime_tail_le {K : Type*} [NormedAddCommGroup K] (N : ℕ) (f : ℕ → K)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, 0 < n → ‖f n‖ ≤ B / Real.sqrt n) :
    ‖∑ p ∈ N.primesLE, ∑ k ∈ range N, f (p ^ (3 + k))‖ ≤
      4 * B * ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hs := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum N.primesLE (fun _ _ => by positivity)) (by positivity))
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  have ha := Nat.prime_of_mem_primesLE hp
  rw [mul_comm 4 B, mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (geometric_tail ha N) hB))
  rw [mul_sum]
  exact sum_le_sum fun k _ => by rw [← div_eq_mul_one_div]; exact hf _ (pow_pos ha.pos _)

end MathlibExt.NumberTheory.ShiftedZetaMoments
