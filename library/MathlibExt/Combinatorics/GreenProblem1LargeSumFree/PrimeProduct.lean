/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Products of `1 + 1 / p` over finite sets of primes

If `P` is a set of at most `N` primes and `N ≥ 2`, then the product of $1 + 1/p$ over `P` is at most
$2 + 16 \log N$ (`prod_one_add_inv_le`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LargeSumFreeSubsets

open Real Finset

noncomputable section

/-- If `P` is a set of at most `N` primes and `N ≥ 2`, then the sum of `log p / p` over `P` is at
most `4 * log N`. -/
private lemma sum_log_div_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (N : ℕ) (hN : P.card ≤ N)
    (h2 : 2 ≤ N) : ∑ p ∈ P, log (p : ℝ) / p ≤ 4 * log (N : ℝ) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 1 ≤ 2 * log (N : ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [log_inv] at h
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast h2 : (2 : ℝ) ≤ N)]
  have row (i : ℕ) (hi : i ∈ range N) :
      (∑ p ∈ P, if p ∣ i + 1 then log (p : ℝ) else 0) ≤ log (N : ℝ) := by
    rw [← sum_filter]
    let S := P.filter (fun p => p ∣ i + 1)
    have hs : S ⊆ (i + 1).primeFactors := fun p h =>
      Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp h).1, (mem_filter.mp h).2, by omega⟩
    have hc : 0 < ∏ p ∈ S, p := prod_pos fun p h => (hp p (mem_filter.mp h).1).pos
    have hb : ∏ p ∈ S, p ≤ N := by
      refine le_trans ?_ (show i + 1 ≤ N from mem_range.mp hi)
      refine Nat.le_of_dvd (by omega) (dvd_trans (prod_dvd_prod_of_subset _ _ id hs)
        (Nat.prod_primeFactors_dvd _))
    have hh := log_le_log (by exact_mod_cast hc : (0 : ℝ) < ↑(∏ p ∈ S, p))
      (by exact_mod_cast hb : (↑(∏ p ∈ S, p) : ℝ) ≤ N)
    rw [Nat.cast_prod, log_prod
      (fun p h => by exact_mod_cast (hp p (mem_filter.mp h).1).ne_zero)] at hh
    exact hh
  have point (p : ℕ) (h : p ∈ P) : (N : ℝ) * (log (p : ℝ) / p) ≤
      (∑ i ∈ range N, if p ∣ i + 1 then log (p : ℝ) else 0) + (log (N : ℝ) + 1) := by
    rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hp p h).pos
    have hl : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (hp p h).one_lt.le)
    rw [← mul_div_assoc, div_le_iff₀ hp0]
    by_cases hb : p ≤ N
    · have hc : (N : ℝ) ≤ (((N / p : ℕ) : ℝ) + 1) * p := by
        exact_mod_cast (show N ≤ (N / p + 1) * p by
          have := Nat.mod_lt N (hp p h).pos
          nlinarith [Nat.div_add_mod N p])
      have hd := log_le_log hp0 (by exact_mod_cast hb : (p : ℝ) ≤ N)
      nlinarith [mul_le_mul_of_nonneg_right hc hl, mul_le_mul_of_nonneg_right hd hp0.le]
    · have ht := log_le_sub_one_of_pos (div_pos hp0 hpos)
      rw [log_div hp0.ne' hpos.ne', le_sub_iff_add_le, le_div_iff₀ hpos] at ht
      have hge : (N : ℝ) ≤ p := by exact_mod_cast (by omega : N ≤ p)
      nlinarith [mul_le_mul_of_nonneg_right hge (show 0 ≤ log (N : ℝ) by linarith),
        mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (N / p)) hl) hp0.le]
  have h := sum_le_sum point
  rw [← Finset.mul_sum, sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul] at h
  have hh := sum_le_sum row
  rw [sum_const, card_range, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hpos
  have hle : (P.card : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ log (N : ℝ) + 1 by linarith),
    mul_le_mul_of_nonneg_left hlog hpos.le]

/-- If `M` is squarefree, then the sum of `1 / d` over the divisors `d` of `M` is the product of
`1 + 1 / p` over the prime factors `p` of `M`. -/
private lemma sum_divisors_inv {M : ℕ} (hM : Squarefree M) :
    ∑ d ∈ M.divisors, (d : ℝ)⁻¹ = ∏ p ∈ M.primeFactors, (1 + (p : ℝ)⁻¹) := by
  let f : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
  have hf : f.IsMultiplicative := ⟨by simp [f], fun {m n} _ => by simp [f, mul_comm]⟩
  exact (hf.prodPrimeFactors_one_add_of_squarefree hM).symm

/-- If `M` is squarefree, then the sum of `log d / d` over the divisors `d` of `M` is at most the
sum of `1 / d` over them times the sum of `log p / p` over the prime factors `p` of `M`. -/
private lemma sum_divisors_log_div_le {M : ℕ} (hM : Squarefree M) :
    ∑ d ∈ M.divisors, log (d : ℝ) / d ≤
      (∑ d ∈ M.divisors, (d : ℝ)⁻¹) * ∑ p ∈ M.primeFactors, log (p : ℝ) / p := by
  have hlog (d : ℕ) (hd : d ∈ M.divisors) :
      log (d : ℝ) / d = ∑ p ∈ M.primeFactors, if p ∣ d then log (p : ℝ) * (d : ℝ)⁻¹ else 0 := by
    have hdM := Nat.dvd_of_mem_divisors hd
    rw [← sum_filter, Nat.primeFactors_filter_dvd_of_dvd hM.ne_zero hdM, ← Finset.sum_mul,
      ← log_prod fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero,
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hM.squarefree_of_dvd hdM),
      div_eq_mul_inv]
  rw [sum_congr rfl hlog, sum_comm, Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hsub : M.divisors.filter (p ∣ ·) ⊆ M.divisors.image (p * ·) := by
    intro d hd
    obtain ⟨hd, e, rfl⟩ := mem_filter.mp hd
    exact mem_image_of_mem _ (Nat.mem_divisors.mpr
      ⟨(dvd_mul_left e p).trans (Nat.dvd_of_mem_divisors hd), hM.ne_zero⟩)
  rw [← sum_filter, ← Finset.mul_sum, div_eq_mul_inv, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq ?_
  rw [sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp'.pos h, Finset.sum_mul]
  exact sum_congr rfl fun e _ => by push_cast; rw [mul_inv, mul_comm]

/-- If $P$ is a set of at most $N$ primes and $N \ge 2$, then
$\prod_{p \in P} (1 + 1/p) \le 2 + 16 \log N$. -/
lemma prod_one_add_inv_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (N : ℕ) (hN : P.card ≤ N)
    (h2 : 2 ≤ N) : ∏ p ∈ P, (1 + (p : ℝ)⁻¹) ≤ 2 + 16 * log (N : ℝ) := by
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  let M := ∏ p ∈ P, p
  have hP : M.primeFactors = P := Nat.primeFactors_prod hp
  have hM : Squarefree M := by simpa only [hP] using Nat.squarefree_prod_primeFactors M
  have hsum := sum_divisors_inv hM
  have hle := sum_divisors_log_div_le hM
  rw [hP] at hsum hle
  rw [← hsum]
  set S := ∑ d ∈ M.divisors, (d : ℝ)⁻¹
  have hS : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hsmall : ∑ d ∈ M.divisors with d ≤ N ^ 8, (d : ℝ)⁻¹ ≤ 1 + 8 * log (N : ℝ) := by
    have h := harmonic_le_one_add_log (N ^ 8)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h
    refine (sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity).trans h
    obtain ⟨hd, hd'⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hd'⟩
  have hterm (d : ℕ) (hd : d ∈ M.divisors) : (d : ℝ)⁻¹ ≤
      (if d ≤ N ^ 8 then (d : ℝ)⁻¹ else 0) + log (d : ℝ) / d / (8 * log (N : ℝ)) := by
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    split_ifs with h
    · exact le_add_of_nonneg_right (by have := log_natCast_nonneg d; positivity)
    · have h' := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr (not_le.mp h).le)
      rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h'
      rw [zero_add, le_div_iff₀ (by positivity), inv_mul_eq_div]
      gcongr
  have h := sum_le_sum hterm
  rw [sum_add_distrib, ← sum_filter, ← sum_div] at h
  have h' : (∑ d ∈ M.divisors, log (d : ℝ) / d) / (8 * log (N : ℝ)) ≤ S / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (sum_log_div_le P hp N hN h2) hS]
  linarith

end

end MathlibExt.Combinatorics.LargeSumFreeSubsets
