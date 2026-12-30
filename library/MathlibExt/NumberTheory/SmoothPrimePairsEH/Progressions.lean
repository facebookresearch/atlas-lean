/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Expansion
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic

/-!
# Discrepancy of one progression

The primitive discrepancy uses the mean over coprime inputs, not the whole dyadic mass.
For moduli smaller than the left endpoint only higher prime powers can be omitted.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real MathlibExt.NumberTheory.PrimeDistribution
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

noncomputable section

/-- The von Mangoldt mass of the inclusive dyadic interval `[N,2N]`. -/
@[expose] public def lambdaSum (N : ℕ) := ∑ n ∈ Icc N (2 * N), vonMangoldt n

/-- Chebyshev's upper bound on the von Mangoldt mass of nonprimes through `2N`. -/
@[expose] public def powerLoss (N : ℕ) : ℝ := 2 * √(2 * (N : ℝ)) * log (2 * N)

/-- Primitive discrepancy of the dyadic von Mangoldt sequence, extended by zero at modulus zero. -/
@[expose] public def dev (N q : ℕ) : ℝ :=
  if h : 0 < q then primitiveDiscrepancy (dyadicVonMangoldt N) ⟨q, h⟩ else 0

private def coprimeSum (N q : ℕ) :=
  ∑ n ∈ Icc N (2 * N), if n.Coprime q then vonMangoldt n else 0

variable {N q W r : ℕ}

/-- The number of integers in `[0,m)` in one class modulo positive `q` differs from
`m/q` by at most one, by `Nat.count_modEq_card`. -/
public theorem residue_count (hq : 0 < q) (a m : ℕ) :
    |(∑ n ∈ range m, residue q a n) - (m : ℝ) / q| ≤ 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo : ((m / q : ℕ) : ℝ) ≤ m / (q : ℝ) := Nat.cast_div_le
  have hhi : m / (q : ℝ) ≤ ((m / q : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hq']
    have h : m ≤ (m / q + 1) * q := by
      rw [add_mul, one_mul, mul_comm]
      exact (Nat.div_add_mod m q).symm.le.trans (Nat.add_le_add_left (Nat.mod_lt m hq).le _)
    exact_mod_cast h
  unfold residue
  rw [sum_boole, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card m hq, abs_le]
  split <;> push_cast <;> constructor <;> linarith

/-- For `N > 0`, the nonprime mass on `[N,2N]` is at most `powerLoss N` by
`Chebyshev.psi_sub_theta_le` and `Chebyshev.psi_sub_theta_eq_sum_not_prime`. -/
public theorem nonprime_le (hN : 0 < N) :
    (∑ n ∈ Icc N (2 * N) with ¬n.Prime, vonMangoldt n) ≤ powerLoss N := by
  have h := Chebyshev.psi_sub_theta_le (show 1 ≤ (2 : ℝ) * N by exact_mod_cast
    (show 1 ≤ 2 * N by omega))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,
    show ⌊(2 : ℝ) * N⌋₊ = 2 * N by norm_cast; exact Nat.floor_natCast _] at h
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ fun n hn =>
    mem_Ioc.mpr ⟨hN.trans_le (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩)
    (fun _ _ _ => vonMangoldt_nonneg)) h

/-- The dyadic discrepancy is nonnegative: it is zero at modulus zero and an absolute
value by `primitiveDiscrepancy_attained` at every positive modulus. -/
public theorem dev_nonneg (N q : ℕ) : 0 ≤ dev N q := by
  unfold dev
  split_ifs with h
  · obtain ⟨a, ha⟩ := primitiveDiscrepancy_attained (dyadicVonMangoldt N) ⟨q, h⟩
    rw [ha]
    exact abs_nonneg _
  · exact le_rfl

private theorem discrepancy_eq (hN : 0 < N) (hq : 0 < q) (a : ℕ) :
    discrepancy (dyadicVonMangoldt N) ⟨q, hq⟩ a =
      (∑ n ∈ Icc N (2 * N), vonMangoldt n * residue q a n) - coprimeSum N q / q.totient := by
  have hh (n : ℕ) : dyadicVonMangoldt N n =
      if n ∈ Icc N (2 * N) then vonMangoldt n else 0 := by
    rw [dyadicVonMangoldt_apply _ (by positivity)]
    exact if_congr (by rw [mem_Icc]; norm_cast) rfl rfl
  have hs : (dyadicVonMangoldt N).support ⊆ Icc N (2 * N) := by
    intro n h
    by_contra hn
    exact Finsupp.mem_support_iff.mp h (by rw [hh, ite_eq_right hn])
  unfold discrepancy coprimeSum
  rw [Finsupp.sum_of_support_subset _ hs _ (by intros; split <;> rfl),
    Finsupp.sum_of_support_subset _ hs _ (by intros; split <;> rfl)]
  congr 1
  · apply sum_congr rfl
    intro n hn
    have hn0 := hN.trans_le (mem_Icc.mp hn).1
    rw [hh, ite_eq_left hn, residue]
    by_cases h : n ≡ a [MOD q]
    · rw [ite_eq_left h, mul_one]
      exact ite_eq_left ⟨hn0, h⟩
    · rw [ite_eq_right h, mul_zero]
      exact ite_eq_right fun k => h k.2
  · congr 1
    apply sum_congr rfl
    intro n hn
    have hn0 := hN.trans_le (mem_Icc.mp hn).1
    rw [hh, ite_eq_left hn]
    exact if_congr (and_iff_right hn0) rfl rfl

private theorem missing_le (hN : 0 < N) (hq : 0 < q) (hlt : q < N) :
    |coprimeSum N q - lambdaSum N| ≤ powerLoss N := by
  apply le_trans _ (nonprime_le hN)
  rw [coprimeSum, lambdaSum, ← sum_sub_distrib, sum_filter]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · have hco := hp.coprime_iff_not_dvd.mpr (fun h =>
      (not_le_of_gt (hlt.trans_le (mem_Icc.mp hn).1)) (Nat.le_of_dvd hq h))
    rw [ite_eq_left hco, sub_self, abs_zero, ite_eq_right (not_not.mpr hp)]
  · rw [ite_eq_left hp]
    split <;> simp [abs_of_nonneg vonMangoldt_nonneg, vonMangoldt_nonneg]

/-- For a positive modulus below `N` and a unit class, the error against the full dyadic
mass divided by the totient is at most the primitive discrepancy plus the nonprime correction. -/
public theorem progression_bound (hN : 0 < N) (hq : 0 < q) (hlt : q < N) (a : (ZMod q)ˣ) :
    |(∑ n ∈ Icc N (2 * N), vonMangoldt n * residue q a.val.val n) -
      lambdaSum N / q.totient| ≤ dev N q + powerLoss N / q.totient := by
  have h := abs_discrepancy_le_primitiveDiscrepancy (dyadicVonMangoldt N) ⟨q, hq⟩ a
  rw [discrepancy_eq hN hq] at h
  rw [dev, dite_eq_left hq, ← sub_add_sub_cancel _ (coprimeSum N q / q.totient : ℝ), ← sub_div]
  apply (abs_add_le ..).trans
  rw [abs_div, Nat.abs_cast]
  exact add_le_add h (div_le_div_of_nonneg_right (missing_le hN hq hlt) (by positivity))

/-- If `W,r` are positive then `r ≤ τ(r) φ(Wr)`. -/
public theorem le_tau_totient (hw : 0 < W) (hr : 0 < r) :
    (r : ℝ) ≤ r.divisors.card * ((W * r).totient : ℝ) := by
  have ht := Nat.le_of_dvd (Nat.totient_pos.mpr (mul_pos hw hr))
    (Nat.totient_dvd_of_dvd (dvd_mul_left r W))
  have h : r ≤ 2 ^ r.primeFactors.card * r.totient := by
    have hp : 0 < ∏ p ∈ r.primeFactors, (p - 1) := by
      apply prod_pos
      intro p h
      have := (Nat.prime_of_mem_primeFactors h).two_le
      omega
    apply le_of_mul_le_mul_right _ hp
    rw [← Nat.totient_mul_prod_primeFactors, mul_assoc, mul_left_comm, ← prod_const,
      ← prod_mul_distrib]
    apply Nat.mul_le_mul_left
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p h
    have := (Nat.prime_of_mem_primeFactors h).two_le
    omega
  apply le_trans (b := (2 : ℝ) ^ r.primeFactors.card * r.totient) (by exact_mod_cast h)
  exact mul_le_mul (two_pow_le hr) (Nat.cast_le.mpr ht) (by positivity) (by positivity)

private theorem class_mass (hN : 0 < N) (hq : 0 < q) (hlt : q < N) (a : ℕ) :
    (∑ n ∈ Icc N (2 * N), vonMangoldt n * residue q a n) ≤
      4 * N * log (2 * N) / (q : ℝ) := by
  have hlog : 0 ≤ log (2 * N) := log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  have hn : (q : ℝ) + 1 ≤ N := by exact_mod_cast hlt
  have hc := (abs_le.mp (residue_count hq a (2 * N + 1))).2
  push_cast at hc
  have hu : (∑ n ∈ range (2 * N + 1), residue q a n) ≤ 4 * N / (q : ℝ) := by
    have hh : (2 * (N : ℝ) + 1) / q + 1 ≤ 4 * N / (q : ℝ) := by
      field_simp
      linarith
    linarith
  have hp (n) : 0 ≤ residue q a n := by unfold residue; split <;> norm_num
  rw [mul_comm _ (log _), mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu hlog)
  rw [Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := Icc N (2 * N))
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2))
    (fun n _ _ => mul_nonneg hlog (hp n)))
  apply sum_le_sum
  intro n hn
  have hn' : 0 < n := hN.trans_le (mem_Icc.mp hn).1
  exact mul_le_mul_of_nonneg_right (vonMangoldt_le_log.trans
    (log_le_log (by positivity) (by exact_mod_cast (mem_Icc.mp hn).2))) (hp _)

private theorem coprime_mass (hN : 0 < N) (q : ℕ) :
    coprimeSum N q ≤ 4 * N * log (2 * N) := by
  have hlog : 0 ≤ log (2 * N) := log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  apply le_trans (b := ∑ _n ∈ Icc N (2 * N), log (2 * (N : ℝ)))
  · apply sum_le_sum
    intro n hn
    have hn' := hN.trans_le (mem_Icc.mp hn).1
    split
    · exact vonMangoldt_le_log.trans (log_le_log (by positivity)
        (by exact_mod_cast (mem_Icc.mp hn).2))
    · exact hlog
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * N + 1 - N ≤ 4 * N by omega)) hlog

/-- For positive `W,r` with `Wr < N`, the dyadic primitive discrepancy is bounded by
`4 N log(2N) τ(r)/r`. -/
public theorem dev_bound (hw : 0 < W) (hr : 0 < r) (hlt : W * r < N) :
    dev N (W * r) ≤ 4 * N * log (2 * N) * ((r.divisors.card : ℝ) / r) := by
  have hq := mul_pos hw hr
  have hN := hq.trans hlt
  unfold dev
  rw [dite_eq_left hq]
  obtain ⟨a, ha⟩ := primitiveDiscrepancy_attained (dyadicVonMangoldt N) ⟨W * r, hq⟩
  rw [ha, discrepancy_eq hN hq]
  let C : ℝ := 4 * N * log (2 * N)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast
    (show 1 ≤ 2 * N by omega)))
  have ht := Nat.totient_pos.mpr hq
  have hle : C / (W * r).totient ≤ C * ((r.divisors.card : ℝ) / r) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      mul_assoc C (r.divisors.card : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_tau_totient hw hr) hC
  have h1 := (class_mass hN hq hlt a.val.val).trans
    ((div_le_div_of_nonneg_left hC (by positivity) (Nat.cast_le.mpr (Nat.totient_le _))).trans hle)
  have h2 := (div_le_div_of_nonneg_right (coprime_mass hN (W * r)) (Nat.cast_nonneg _)).trans hle
  have h3 : 0 ≤ coprimeSum N (W * r) := sum_nonneg fun n _ => by
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  have h4 : 0 ≤ ∑ n ∈ Icc N (2 * N), vonMangoldt n * residue (W * r) a.val.val n := by
    apply sum_nonneg
    intro n _
    exact mul_nonneg vonMangoldt_nonneg (by unfold residue; split <;> norm_num)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (div_nonneg h3 (by positivity))).trans h1,
    (sub_le_self _ h4).trans h2⟩

end

end MetaMathlibExt.SmoothPrimePairsEH
