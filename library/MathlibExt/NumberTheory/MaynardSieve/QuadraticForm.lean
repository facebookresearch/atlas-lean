/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.TotientSums
public import MathlibExt.NumberTheory.MaynardSieve.Weights
import Mathlib.Data.Nat.GCD.Prime

/-!
# The quadratic forms of Maynard's sieve

For a function `c` on the primes put `c(n) = ∏_{p ∣ n} c(p)` and `c*(n) = ∏_{p ∣ n} (c(p) - 1)`.
This module diagonalises the form `∑'_{d, e} λ_d λ_e / ∏ c([dᵢ, eᵢ])`, the sum running over pairs
with `dᵢ` and `eⱼ` coprime for `i ≠ j`, whose coefficients are
`λ_d = (∏ μ(dᵢ) c(dᵢ)) ∑_{d ∣ r} y_r / ∏ c*(rᵢ)`. The case `c(p) = p` is the main term of the sum
of the sieve weights, and the case `c(p) = p - 1` is that of the prime-weighted sums.

## Main results

* `abs_sum_dualCoeff_mul_sub_diag_le`: the form is close to the diagonal sum `∑_r y_r² / ∏ c*(rᵢ)`.
* `abs_mainTermOne_sub_le`: the main term of the sum of the sieve weights against the sum of
  `F(log u / log R)²` with the weights `∏ μ(uᵢ)² 1_{(uᵢ, W) = 1} / φ(uᵢ)`.

## References

* J. Maynard, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), no. 1, 383–413,
  Proposition 4.1 and Sections 5–6.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology
open ArithmeticFunction (prodPrimeFactors_apply)
open ArithmeticFunction.IsMultiplicative (prodPrimeFactors)
open scoped ArithmeticFunction

private theorem prodPrimeFactors_prime (c : ℕ → ℝ) {q : ℕ} (hq : q.Prime) :
    ∏ᵖ p ∣ q, c p = c q := by
  rw [prodPrimeFactors_apply hq.ne_zero, hq.primeFactors, Finset.prod_singleton]

private theorem prodPrimeFactors_pos {c : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, 0 < c p) : 0 < ∏ᵖ p ∣ n, c p := by
  rw [prodPrimeFactors_apply hn]
  exact Finset.prod_pos h

theorem moebius_eq_prodPrimeFactors {n : ℕ} (hn : Squarefree n) :
    ((ArithmeticFunction.moebius n : ℤ) : ℝ) = ∏ᵖ _p ∣ n, (-1) := by
  have h := ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors n
    n.primeFactors subset_rfl
  rw [Nat.prod_primeFactors_of_squarefree hn] at h
  rw [h, prodPrimeFactors_apply hn.ne_zero]
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
  norm_num

/-- **One variable of the kernel.** For `t` squarefree,
`∑_{e ∣ t, (D, e) = 1} μ(e) ∏_{p ∣ (d, e)} c(p)` is the product over `p ∣ t` of `1` if `p ∣ D`,
`1 - c(p)` if `p ∤ D` and `p ∣ d`, and `0` otherwise. -/
private theorem sum_divisors_coprime_moebius_gcd (c : ℕ → ℝ) (D d : ℕ) {t : ℕ} (ht : Squarefree t) :
    ∑ e ∈ t.divisors, (if Nat.Coprime D e then
        ((ArithmeticFunction.moebius e : ℤ) : ℝ) * ∏ᵖ p ∣ Nat.gcd d e, c p else 0) =
      ∏ p ∈ t.primeFactors, (if p ∣ D then 1 else if p ∣ d then 1 - c p else 0) := by
  set G : ArithmeticFunction ℝ := ⟨fun e => if Nat.Coprime D e then
    ((ArithmeticFunction.moebius e : ℤ) : ℝ) * ∏ᵖ p ∣ Nat.gcd d e, c p else 0, by simp⟩ with hG
  have hGapp : ∀ e, G e = if Nat.Coprime D e then
    ((ArithmeticFunction.moebius e : ℤ) : ℝ) * ∏ᵖ p ∣ Nat.gcd d e, c p else 0 := fun e => rfl
  have hGmul : G.IsMultiplicative := by
    refine ⟨by simp [hGapp], fun {m n} hmn => ?_⟩
    rw [hGapp, hGapp, hGapp]
    by_cases h1 : Nat.Coprime D m
    · by_cases h2 : Nat.Coprime D n
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (Nat.Coprime.mul_right h1 h2),
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
          Nat.Coprime.gcd_mul d hmn, (prodPrimeFactors c).map_mul_of_coprime
            (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right d m)
              (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right d n) hmn))]
        push_cast
        ring
      · rw [ite_eq_right h2, mul_zero, ite_eq_right]
        exact fun h => h2 (Nat.Coprime.coprime_mul_left_right h)
    · rw [ite_eq_right h1, zero_mul, ite_eq_right]
      exact fun h => h1 (Nat.Coprime.coprime_mul_right_right h)
  have h := hGmul.prodPrimeFactors_one_add_of_squarefree ht
  simp only [hGapp] at h
  rw [← h]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hcop : Nat.Coprime D p ↔ ¬ p ∣ D := by
    rw [Nat.coprime_comm]; exact Nat.Prime.coprime_iff_not_dvd hpp
  rw [ArithmeticFunction.moebius_apply_prime hpp]
  by_cases h1 : p ∣ D
  · rw [ite_eq_left h1, ite_eq_right (fun h' => hcop.mp h' h1), add_zero]
  · rw [ite_eq_right h1, ite_eq_left (hcop.mpr h1)]
    by_cases h2 : p ∣ d
    · rw [ite_eq_left h2, Nat.gcd_eq_right h2, prodPrimeFactors_prime c hpp]
      push_cast; ring
    · rw [ite_eq_right h2]
      have : Nat.gcd d p = 1 := by
        rw [Nat.gcd_comm]; exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr h2
      rw [this, (prodPrimeFactors c).map_one]
      push_cast; ring

/-- The kernel `∑_{d ∣ r, e ∣ t} ∏ᵢ μ(dᵢ) μ(eᵢ) ∏_{p ∣ (dᵢ, eᵢ)} c(p)` of the sieve's quadratic
form, over the componentwise divisors `d` of `r` and `e` of `t` with `dᵢ`, `eⱼ` coprime for `i ≠ j`.
-/
private noncomputable def sieveKernel (c : ℕ → ℝ) {k : ℕ} (r t : Fin k → ℕ) : ℝ :=
  ∑ d ∈ Fintype.piFinset fun i => (r i).divisors, ∑ e ∈ Fintype.piFinset fun i => (t i).divisors,
    if CrossCoprime d e then
      (∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)) *
        ∏ i, (((ArithmeticFunction.moebius (e i) : ℤ) : ℝ) * ∏ᵖ p ∣ Nat.gcd (d i) (e i), c p)
    else 0

/-- **The kernel is symmetric.** -/
private theorem sieveKernel_comm (c : ℕ → ℝ) {k : ℕ} (r t : Fin k → ℕ) :
    sieveKernel c r t = sieveKernel c t r := by
  unfold sieveKernel
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  have hiff : CrossCoprime d e ↔ CrossCoprime e d :=
    ⟨fun h i j hij => (h j i hij.symm).symm, fun h i j hij => (h j i hij.symm).symm⟩
  simp only [hiff]
  split_ifs
  · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [Nat.gcd_comm]
    ring
  · rfl

/-- **The inner sum of the kernel.** -/
private theorem sum_sieveKernel_inner (c : ℕ → ℝ) {k : ℕ} (d : Fin k → ℕ) {t : Fin k → ℕ}
    (ht : ∀ j, Squarefree (t j)) :
    ∑ e ∈ Fintype.piFinset fun i => (t i).divisors,
      (if CrossCoprime d e then
        ∏ i, (((ArithmeticFunction.moebius (e i) : ℤ) : ℝ) * ∏ᵖ p ∣ Nat.gcd (d i) (e i), c p)
      else 0) =
      ∏ j, ∏ p ∈ (t j).primeFactors,
        (if p ∣ ∏ i ∈ Finset.univ.erase j, d i then 1 else if p ∣ d j then 1 - c p else 0) := by
  classical
  have h1 : ∀ j, ∏ p ∈ (t j).primeFactors,
      (if p ∣ ∏ i ∈ Finset.univ.erase j, d i then 1 else if p ∣ d j then 1 - c p else 0) =
      ∑ e ∈ (t j).divisors, (if Nat.Coprime (∏ i ∈ Finset.univ.erase j, d i) e then
        ((ArithmeticFunction.moebius e : ℤ) : ℝ) * ∏ᵖ p ∣ Nat.gcd (d j) e, c p else 0) :=
    fun j => (sum_divisors_coprime_moebius_gcd c _ (d j) (ht j)).symm
  rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_ite_zero]
  have hiff : (∀ j ∈ Finset.univ, Nat.Coprime (∏ i ∈ Finset.univ.erase j, d i) (e j)) ↔
      CrossCoprime d e := by
    constructor
    · intro h i j hij
      exact (Nat.coprime_prod_left_iff.mp (h j (Finset.mem_univ j))) i
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    · intro h j _
      exact Nat.coprime_prod_left_iff.mpr fun i hi => h i j (Finset.mem_erase.mp hi).1
  simp only [hiff]

/-- **The kernel after summing over `e`.** -/
private theorem sieveKernel_eq_sum (c : ℕ → ℝ) {k : ℕ} (r : Fin k → ℕ) {t : Fin k → ℕ}
    (ht : ∀ j, Squarefree (t j)) :
    sieveKernel c r t = ∑ d ∈ Fintype.piFinset fun i => (r i).divisors,
      (∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)) * ∏ j, ∏ p ∈ (t j).primeFactors,
        (if p ∣ ∏ i ∈ Finset.univ.erase j, d i then 1 else if p ∣ d j then 1 - c p else 0) := by
  unfold sieveKernel
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← sum_sieveKernel_inner c d ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- **A non-zero inner sum forces `∏ tⱼ ∣ ∏ dᵢ`.** -/
private theorem prod_dvd_prod_of_inner_ne_zero (c : ℕ → ℝ) {k : ℕ} (d : Fin k → ℕ) {t : Fin k → ℕ}
    (ht : Squarefree (∏ j, t j))
    (h : ∏ j, ∏ p ∈ (t j).primeFactors, (if p ∣ ∏ i ∈ Finset.univ.erase j, d i then (1 : ℝ) else
      if p ∣ d j then 1 - c p else 0) ≠ 0) :
    ∏ j, t j ∣ ∏ i, d i := by
  rw [← Nat.prod_primeFactors_of_squarefree ht]
  refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨j, -, hj⟩ := (hpp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
  have h1 := Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
  have htj : t j ≠ 0 := fun h0 => ht.ne_zero (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  have h2 := Finset.prod_ne_zero_iff.mp h1 p (Nat.mem_primeFactors.mpr ⟨hpp, hj, htj⟩)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  by_cases h3 : p ∣ ∏ i ∈ Finset.univ.erase j, d i
  · exact Dvd.dvd.mul_left h3 _
  · rw [ite_eq_right h3] at h2
    by_cases h4 : p ∣ d j
    · exact Dvd.dvd.mul_right h4 _
    · rw [ite_eq_right h4] at h2
      exact absurd rfl h2

/-- **The kernel vanishes unless `∏ rᵢ = ∏ tⱼ`.** -/
private theorem sieveKernel_eq_zero (c : ℕ → ℝ) {k W : ℕ} {r t : Fin k → ℕ} (hr : IsSieveTuple W r)
    (ht : IsSieveTuple W t) (hne : ∏ i, r i ≠ ∏ i, t i) : sieveKernel c r t = 0 := by
  have key : ∀ {r t : Fin k → ℕ}, IsSieveTuple W r → IsSieveTuple W t →
      sieveKernel c r t ≠ 0 → ∏ i, t i ∣ ∏ i, r i := by
    intro r t _ ht h
    rw [sieveKernel_eq_sum c r ht.squarefree] at h
    obtain ⟨d, hd, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine (prod_dvd_prod_of_inner_ne_zero c d ht.1 (right_ne_zero_of_mul hdne)).trans ?_
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
      Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hd i)
  by_contra h
  exact hne (Nat.dvd_antisymm (key ht hr (by rwa [sieveKernel_comm])) (key hr ht h))

/-- **The kernel when `∏ rᵢ = ∏ tⱼ`.** -/
private theorem sieveKernel_of_prod_eq (c : ℕ → ℝ) {k W : ℕ} {r t : Fin k → ℕ}
    (hr : IsSieveTuple W r) (ht : IsSieveTuple W t) (heq : ∏ i, r i = ∏ i, t i) :
    sieveKernel c r t = (∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)) *
      ∏ j, ∏ p ∈ (t j).primeFactors, (if p ∣ r j then 1 - c p else 1) := by
  classical
  rw [sieveKernel_eq_sum c r ht.squarefree]
  rw [Finset.sum_eq_single r]
  · congr 1
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpr : p ∣ r j * ∏ i ∈ Finset.univ.erase j, r i := by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ j), heq]
      exact (Nat.dvd_of_mem_primeFactors hp).trans (Finset.dvd_prod_of_mem t (Finset.mem_univ j))
    by_cases h1 : p ∣ ∏ i ∈ Finset.univ.erase j, r i
    · rw [ite_eq_left h1, ite_eq_right]
      intro h2
      obtain ⟨i, hi, hpi⟩ := (hpp.prime.dvd_finsetProd_iff _).mp h1
      exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (hr.coprime (Finset.mem_erase.mp hi).1)
        hpi h2)
    · rw [ite_eq_right h1]
      have h2 : p ∣ r j := (hpp.dvd_mul.mp hpr).resolve_right h1
      rw [ite_eq_left h2, ite_eq_left h2]
  · intro d hd hdr
    by_contra h
    apply hdr
    have hdvd := prod_dvd_prod_of_inner_ne_zero c d ht.1 (right_ne_zero_of_mul h)
    rw [← heq] at hdvd
    have hdi : ∀ i, d i ∣ r i := fun i => Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hd i)
    funext i
    refine Nat.dvd_antisymm (hdi i) ?_
    have h1 : r i ∣ d i * ∏ j ∈ Finset.univ.erase i, d j := by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (Finset.dvd_prod_of_mem r (Finset.mem_univ i)).trans hdvd
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
    refine Nat.Coprime.prod_right fun j hj => ?_
    exact Nat.Coprime.coprime_dvd_right (hdi j) (hr.coprime (Finset.mem_erase.mp hj).1.symm)
  · intro h
    exact absurd (Fintype.mem_piFinset.mpr fun i =>
      Nat.mem_divisors.mpr ⟨dvd_rfl, hr.ne_zero i⟩) h

/-- **The kernel on the diagonal.** -/
private theorem sieveKernel_self (c : ℕ → ℝ) {k W : ℕ} {r : Fin k → ℕ} (hr : IsSieveTuple W r) :
    sieveKernel c r r = ∏ i, ∏ᵖ p ∣ r i, (c p - 1) := by
  rw [sieveKernel_of_prod_eq c hr hr rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [moebius_eq_prodPrimeFactors (hr.squarefree i), prodPrimeFactors_apply (hr.ne_zero i),
    prodPrimeFactors_apply (hr.ne_zero i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp)]
  ring

/-- **The size of the kernel when `∏ rᵢ = ∏ tⱼ`.** -/
private theorem abs_sieveKernel_of_prod_eq {c : ℕ → ℝ} {k W : ℕ}
    (hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → 1 ≤ c p) {r t : Fin k → ℕ} (hr : IsSieveTuple W r)
    (ht : IsSieveTuple W t) (heq : ∏ i, r i = ∏ i, t i) :
    |sieveKernel c r t| = ∏ i, ∏ᵖ p ∣ Nat.gcd (r i) (t i), (c p - 1) := by
  rw [sieveKernel_of_prod_eq c hr ht heq, abs_mul, Finset.abs_prod, Finset.abs_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : |((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)| = 1 := by
    have := ArithmeticFunction.abs_moebius_eq_one_of_squarefree (hr.squarefree i)
    exact_mod_cast this
  rw [h1, one_mul, Finset.abs_prod, prodPrimeFactors_apply (Nat.gcd_ne_zero_left (hr.ne_zero i)),
    Nat.primeFactors_gcd (hr.ne_zero i) (ht.ne_zero i), Finset.inter_comm,
    ← Finset.filter_mem_eq_inter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpW : ¬ p ∣ W := fun h => hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (ht.coprime_W i)
    (Nat.dvd_of_mem_primeFactors hp) h)
  have hiff : p ∣ r i ↔ p ∈ (r i).primeFactors :=
    ⟨fun h => Nat.mem_primeFactors.mpr ⟨hpp, h, hr.ne_zero i⟩, Nat.dvd_of_mem_primeFactors⟩
  by_cases h2 : p ∣ r i
  · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2), abs_sub_comm, abs_of_nonneg]
    linarith [hc p hpp hpW]
  · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h)), abs_one]

/-- The sieve coefficients `(∏ᵢ μ(dᵢ) c(dᵢ)) ∑_{d ∣ r} y_r / ∏ᵢ c*(rᵢ)` on the sieve tuples `d` for
`W`, and `0` elsewhere, where `c(n) = ∏_{p ∣ n} c(p)`, `c*(n) = ∏_{p ∣ n} (c(p) - 1)`, and `r` runs
over the tuples with `1 ≤ rᵢ ≤ M` and `dᵢ ∣ rᵢ` for every `i`. -/
noncomputable def dualCoeff (W : ℕ) {k : ℕ} (c : ℕ → ℝ) (M : ℕ) (y : (Fin k → ℕ) → ℝ)
    (d : Fin k → ℕ) : ℝ :=
  if IsSieveTuple W d then
    (∏ i, (((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * ∏ᵖ p ∣ d i, c p)) *
      ∑ r ∈ tupleBox k M,
        if ∀ i, d i ∣ r i then y r / ∏ i, ∏ᵖ p ∣ r i, (c p - 1) else 0
  else 0

/-- The weight `1/c*(n)`, with `c*(n) = ∏_{p ∣ n} (c(p) - 1)`, on squarefree `n` coprime to `W`, and
`0` elsewhere. -/
noncomputable def dualWeight (W : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Squarefree n ∧ Nat.Coprime n W then 1 / ∏ᵖ p ∣ n, (c p - 1) else 0

theorem dualWeight_nonneg {W : ℕ} {c : ℕ → ℝ} (hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → 1 < c p)
    (n : ℕ) : 0 ≤ dualWeight W c n := by
  unfold dualWeight
  split_ifs with h
  · refine (one_div_pos.mpr (prodPrimeFactors_pos h.1.ne_zero fun p hp => ?_)).le
    have hpp := Nat.prime_of_mem_primeFactors hp
    have := hc p hpp fun hW => hpp.one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes h.2 (Nat.dvd_of_mem_primeFactors hp) hW)
    linarith
  · exact le_rfl

theorem dualWeight_one (W : ℕ) (c : ℕ → ℝ) : dualWeight W c 1 = 1 := by
  simp [dualWeight]

theorem IsSieveTuple.prodPrimeFactors_pos {W k : ℕ} {c : ℕ → ℝ}
    (hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → 1 < c p) {r : Fin k → ℕ} (hr : IsSieveTuple W r)
    (i : Fin k) : 0 < ∏ᵖ p ∣ r i, (c p - 1) := by
  refine MaynardSieve.prodPrimeFactors_pos (hr.ne_zero i) fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have := hc p hpp fun hW => hpp.one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes (hr.coprime_W i) (Nat.dvd_of_mem_primeFactors hp) hW)
  linarith

/-- **`dualCoeff` as a sum over the box.** -/
private theorem dualCoeff_eq_sum {W k : ℕ} (c : ℕ → ℝ) (M : ℕ) {y : (Fin k → ℕ) → ℝ}
    (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r) (d : Fin k → ℕ) :
    dualCoeff W c M y d = ∑ r ∈ tupleBox k M, if ∀ i, d i ∣ r i then
      (∏ i, (((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * ∏ᵖ p ∣ d i, c p)) *
        (y r / ∏ i, ∏ᵖ p ∣ r i, (c p - 1)) else 0 := by
  unfold dualCoeff
  split_ifs with hd
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  · symm
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hdr
    · have : y r = 0 := by
        by_contra h
        exact hd ((hy r h).of_dvd hdr)
      rw [this, zero_div, mul_zero]
    · rfl

/-- **The quadratic form through the kernel.** Let `c(p) > 1` for the primes `p ∤ W`, let `y` be
supported on sieve tuples for `W`, and let `λ = dualCoeff W c M y` and `K = sieveKernel c`. Then
`∑'_{d, e} λ_d λ_e / ∏ c([dᵢ, eᵢ]) = ∑_{r, t} (y_r / ∏ c*(rᵢ)) (y_t / ∏ c*(tᵢ)) K(r, t)`, where all
entries run over `[1, M]` and the first sum is over the pairs with `dᵢ`, `eⱼ` coprime for `i ≠ j`.
-/
private theorem sum_dualCoeff_mul_eq {W k : ℕ} {c : ℕ → ℝ}
    (hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → 1 < c p) (M : ℕ) {y : (Fin k → ℕ) → ℝ}
    (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r) :
    ∑ d ∈ tupleBox k M, ∑ e ∈ tupleBox k M, (if CrossCoprime d e then
        dualCoeff W c M y d * dualCoeff W c M y e / ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), c p
      else 0) =
      ∑ r ∈ tupleBox k M, ∑ t ∈ tupleBox k M,
        (y r / ∏ i, ∏ᵖ p ∣ r i, (c p - 1)) *
          (y t / ∏ i, ∏ᵖ p ∣ t i, (c p - 1)) * sieveKernel c r t := by
  classical
  set Y : (Fin k → ℕ) → ℝ := fun r => y r / ∏ i, (∏ᵖ p ∣ r i, (c p - 1)) with hY
  set P : (Fin k → ℕ) → ℝ := fun d =>
    ∏ i, (((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * ∏ᵖ p ∣ d i, c p) with hP
  set Bx := tupleBox k M with hBx
  have hD : ∀ d, dualCoeff W c M y d = ∑ r ∈ Bx, if ∀ i, d i ∣ r i then P d * Y r else 0 :=
    dualCoeff_eq_sum c M hy
  have h1 : ∀ d e, (if CrossCoprime d e then
        dualCoeff W c M y d * dualCoeff W c M y e / ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), c p
      else 0) = ∑ r ∈ Bx, ∑ t ∈ Bx, if (∀ i, d i ∣ r i) then (if (∀ i, e i ∣ t i) then
        (if CrossCoprime d e then P d * P e / ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), c p else 0) *
          (Y r * Y t) else 0) else 0 := by
    intro d e
    split_ifs with hC
    · rw [hD d, hD e, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    · symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
      split_ifs <;> simp
  simp_rw [h1]
  calc ∑ d ∈ Bx, ∑ e ∈ Bx, ∑ r ∈ Bx, ∑ t ∈ Bx, (if (∀ i, d i ∣ r i) then (if (∀ i, e i ∣ t i) then
        (if CrossCoprime d e then P d * P e / ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), c p else 0) *
          (Y r * Y t) else 0) else 0)
      = ∑ r ∈ Bx, ∑ t ∈ Bx, ∑ d ∈ Bx, ∑ e ∈ Bx, (if (∀ i, d i ∣ r i) then
          (if (∀ i, e i ∣ t i) then
        (if CrossCoprime d e then P d * P e / ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), c p else 0) *
          (Y r * Y t) else 0) else 0) := by
        rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
    _ = ∑ r ∈ Bx, ∑ t ∈ Bx, Y r * Y t * sieveKernel c r t := by
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun t ht => ?_
        by_cases hz : Y r * Y t = 0
        · rw [hz, zero_mul]
          refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
          split_ifs <;> simp
        have hsr : IsSieveTuple W r := hy r fun h => hz (by simp [hY, h])
        have hst : IsSieveTuple W t := hy t fun h => hz (by simp [hY, h])
        have hfil : ∀ {u : Fin k → ℕ}, u ∈ Bx → IsSieveTuple W u →
            Bx.filter (fun d => ∀ i, d i ∣ u i) = Fintype.piFinset fun i => (u i).divisors := by
          intro u hu hsu
          ext d
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨-, h⟩ i
            exact Nat.mem_divisors.mpr ⟨h i, hsu.ne_zero i⟩
          · intro h
            refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun i => Nat.dvd_of_mem_divisors (h i)⟩
            have hui := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hu) i)
            have hdi := Nat.dvd_of_mem_divisors (h i)
            exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdi hui.1,
              le_trans (Nat.le_of_dvd hui.1 hdi) hui.2⟩
        rw [← Finset.sum_filter_add_sum_filter_not Bx (fun d => ∀ i, d i ∣ r i)]
        have hz2 : ∑ d ∈ Bx.filter (fun d => ¬ ∀ i, d i ∣ r i), ∑ e ∈ Bx,
            (if (∀ i, d i ∣ r i) then (if (∀ i, e i ∣ t i) then
              (if CrossCoprime d e then P d * P e / ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), c p
                else 0) * (Y r * Y t) else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun e _ => ?_
          rw [ite_eq_right (Finset.mem_filter.mp hd).2]
        rw [hz2, add_zero, hfil hr hsr, sieveKernel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdr : ∀ i, d i ∣ r i := fun i =>
          Nat.dvd_of_mem_divisors ((Fintype.mem_piFinset.mp hd) i)
        have hsd := hsr.of_dvd hdr
        simp only [hdr, implies_true, ite_true]
        rw [← Finset.sum_filter, hfil ht hst, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have het : ∀ i, e i ∣ t i := fun i =>
          Nat.dvd_of_mem_divisors ((Fintype.mem_piFinset.mp he) i)
        have hse := hst.of_dvd het
        split_ifs with hC
        · have hpos : ∀ {u : Fin k → ℕ}, IsSieveTuple W u → ∀ i, ∀ p ∈ (u i).primeFactors,
              0 < c p := by
            intro u hu i p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have := hc p hpp fun hW => hpp.one_lt.ne'
              (Nat.eq_one_of_dvd_coprimes (hu.coprime_W i) (Nat.dvd_of_mem_primeFactors hp) hW)
            linarith
          have hterm : P d * P e / ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), c p =
              (∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)) *
                ∏ i, (((ArithmeticFunction.moebius (e i) : ℤ) : ℝ) *
                  ∏ᵖ p ∣ Nat.gcd (d i) (e i), c p) := by
            simp only [hP]
            rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hl : 0 < ∏ᵖ p ∣ Nat.lcm (d i) (e i), c p := by
              refine prodPrimeFactors_pos (Nat.lcm_ne_zero (hsd.ne_zero i) (hse.ne_zero i))
                fun p hp => ?_
              have hpp := Nat.prime_of_mem_primeFactors hp
              rcases hpp.dvd_lcm.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
              · exact hpos hsd i p (Nat.mem_primeFactors.mpr ⟨hpp, h, hsd.ne_zero i⟩)
              · exact hpos hse i p (Nat.mem_primeFactors.mpr ⟨hpp, h, hse.ne_zero i⟩)
            have := (prodPrimeFactors c).lcm_apply_mul_gcd_apply (x := d i) (y := e i)
            rw [div_eq_iff hl.ne']
            linear_combination (-((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) *
              ((ArithmeticFunction.moebius (e i) : ℤ) : ℝ)) * this
          rw [hterm]
          ring
        · simp

/-- **A divisor of a product of pairwise coprime numbers splits along the factors.** -/
private theorem eq_prod_gcd_of_dvd_prod {ι : Type*} [Fintype ι] {n : ℕ} {t : ι → ℕ}
    (ht : ∀ i j, i ≠ j → Nat.Coprime (t i) (t j)) (hn : n ∣ ∏ j, t j) :
    n = ∏ j, Nat.gcd n (t j) := by
  classical
  have key : ∀ s : Finset ι, Nat.gcd n (∏ j ∈ s, t j) = ∏ j ∈ s, Nat.gcd n (t j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Nat.Coprime.gcd_mul n, ih]
      exact Nat.Coprime.prod_right fun i hi => ht j i fun h => hj (h ▸ hi)
  rw [← key, Nat.gcd_eq_left hn]

/-- The matrix weight: `1/c*` on the diagonal, `1/(c*)²` off it. -/
private noncomputable def matrixWeight (W : ℕ) (c : ℕ → ℝ) {k : ℕ} (s : Fin k × Fin k → ℕ) : ℝ :=
  ∏ x, if x.1 = x.2 then dualWeight W c (s x) else dualWeight W c (s x) ^ 2

/-- **The size of an off-diagonal term as a matrix weight.** -/
private theorem prod_gcd_div_eq_matrixWeight {W k : ℕ} {c : ℕ → ℝ}
    (hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → 1 < c p) {r t : Fin k → ℕ} (hr : IsSieveTuple W r)
    (ht : IsSieveTuple W t) (heq : ∏ i, r i = ∏ i, t i) :
    (∏ i, ∏ᵖ p ∣ Nat.gcd (r i) (t i), (c p - 1)) /
        ((∏ i, ∏ᵖ p ∣ r i, (c p - 1)) * ∏ i, ∏ᵖ p ∣ t i, (c p - 1)) =
      matrixWeight W c fun x : Fin k × Fin k => Nat.gcd (r x.1) (t x.2) := by
  classical
  set q : Fin k → Fin k → ℝ := fun i j => ∏ᵖ p ∣ Nat.gcd (r i) (t j), (c p - 1)
    with hq
  have hrsplit : ∀ i, ∏ᵖ p ∣ r i, (c p - 1) = ∏ j, q i j := by
    intro i
    have h1 := eq_prod_gcd_of_dvd_prod (n := r i) (t := t) (fun i j hij => ht.coprime hij)
      (heq ▸ Finset.dvd_prod_of_mem r (Finset.mem_univ i))
    conv_lhs => rw [h1]
    refine (prodPrimeFactors _).map_prod _ _ fun j _ j' _ hjj' => ?_
    exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _) (ht.coprime hjj'))
  have htsplit : ∀ j, ∏ᵖ p ∣ t j, (c p - 1) = ∏ i, q i j := by
    intro j
    have h1 := eq_prod_gcd_of_dvd_prod (n := t j) (t := r) (fun i j hij => hr.coprime hij)
      (heq ▸ Finset.dvd_prod_of_mem t (Finset.mem_univ j))
    conv_lhs => rw [h1]
    rw [(prodPrimeFactors _).map_prod _ _ fun i _ i' _ hii' => Nat.Coprime.coprime_dvd_left
      (Nat.gcd_dvd_right _ _) (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _)
        (hr.coprime hii'))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hq, Nat.gcd_comm]
  have hqpos : ∀ i j, 0 < q i j := by
    intro i j
    refine prodPrimeFactors_pos (Nat.gcd_ne_zero_left (hr.ne_zero i)) fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have := hc p hpp fun hW => hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (hr.coprime_W i)
      ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)) hW)
    linarith
  have hw : ∀ i j, dualWeight W c (Nat.gcd (r i) (t j)) = 1 / q i j := by
    intro i j
    unfold dualWeight
    rw [ite_eq_left ⟨(hr.squarefree i).squarefree_of_dvd (Nat.gcd_dvd_left _ _),
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) (hr.coprime_W i)⟩]
  have hdiag : ∏ i, ∏ᵖ p ∣ Nat.gcd (r i) (t i), (c p - 1) =
      ∏ i, ∏ j, if i = j then q i j else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  rw [hdiag, Finset.prod_congr rfl fun i _ => hrsplit i, Finset.prod_congr rfl fun j _ => htsplit j,
    Finset.prod_comm (f := fun j i => q i j), ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,
    matrixWeight, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only
  rw [hw]
  have := hqpos i j
  split_ifs
  · field_simp
  · field_simp

/-- The matrices with entries in `[1, M]` in the rows and columns of `I` and `1` elsewhere. -/
private def matrixBox {k : ℕ} (I : Finset (Fin k)) (M : ℕ) : Finset (Fin k × Fin k → ℕ) :=
  Fintype.piFinset fun x => if x.1 ∈ I ∧ x.2 ∈ I then Finset.Icc 1 M else {1}

/-- **Sum of the matrix weights over the matrices with a non-trivial off-diagonal entry.** -/
private theorem sum_matrixWeight_le {W k : ℕ} {c : ℕ → ℝ}
    (hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → 1 < c p) (I : Finset (Fin k)) (M : ℕ) :
    ∑ s ∈ (matrixBox I M).filter (fun s => ∃ x : Fin k × Fin k, x.1 ≠ x.2 ∧ s x ≠ 1),
        matrixWeight W c s ≤
      (∑ u ∈ Finset.Icc 1 M, dualWeight W c u) ^ I.card *
        ((1 + ∑ u ∈ Finset.Icc 2 M, dualWeight W c u ^ 2) ^ (k * k) - 1) := by
  classical
  set A := ∑ u ∈ Finset.Icc 1 M, dualWeight W c u with hA
  set T := ∑ u ∈ Finset.Icc 2 M, dualWeight W c u ^ 2 with hT
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun u _ => dualWeight_nonneg hc u
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hsplit := Finset.sum_filter_add_sum_filter_not (matrixBox I M)
    (fun s => ∃ x : Fin k × Fin k, x.1 ≠ x.2 ∧ s x ≠ 1) (matrixWeight W c)
  -- the total
  have hone : ∑ u ∈ Finset.Icc 1 M, dualWeight W c u ^ 2 ≤ 1 + T := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0
      rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
      linarith
    · rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl,
        Finset.sum_eq_sum_Ico_succ_bot (by omega), dualWeight_one, one_pow, hT]
      exact le_rfl
  have hdiagprod : ∏ x : Fin k × Fin k, (if x.1 = x.2 ∧ x.1 ∈ I then A else 1) = A ^ I.card := by
    rw [Fintype.prod_prod_type]
    have h1 : ∀ i : Fin k, ∏ j : Fin k, (if i = j ∧ i ∈ I then A else 1) =
        if i ∈ I then A else 1 := by
      intro i
      by_cases hi : i ∈ I
      · simp [hi]
      · simp [hi]
    simp only [h1]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have htotal : ∑ s ∈ matrixBox I M, matrixWeight W c s ≤ A ^ I.card * (1 + T) ^ (k * k) := by
    have e1 : ∑ s ∈ matrixBox I M, matrixWeight W c s =
        ∏ x : Fin k × Fin k, ∑ u ∈ (if x.1 ∈ I ∧ x.2 ∈ I then Finset.Icc 1 M else {1}),
          (if x.1 = x.2 then dualWeight W c u else dualWeight W c u ^ 2) := by
      rw [Finset.prod_univ_sum]
      rfl
    rw [e1]
    calc _ ≤ ∏ x : Fin k × Fin k, ((if x.1 = x.2 ∧ x.1 ∈ I then A else 1) * (1 + T)) := by
          refine Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun u _ => ?_) fun x _ => ?_
          · split_ifs
            · exact dualWeight_nonneg hc u
            · exact sq_nonneg _
          · by_cases hx : x.1 = x.2
            · simp only [hx, ite_true, true_and, and_self]
              by_cases hxI : x.2 ∈ I
              · simp only [hxI, ite_true]
                exact le_mul_of_one_le_right hA0 (by linarith)
              · simp only [hxI, ite_false, Finset.sum_singleton, dualWeight_one]
                linarith
            · simp only [hx, ite_false, false_and, one_mul]
              split_ifs
              · exact hone
              · rw [Finset.sum_singleton, dualWeight_one, one_pow]; linarith
      _ = A ^ I.card * (1 + T) ^ (k * k) := by
          rw [Finset.prod_mul_distrib, hdiagprod, Finset.prod_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin]
  -- the diagonal matrices
  have hdiag : ∑ s ∈ (matrixBox I M).filter
      (fun s => ¬ ∃ x : Fin k × Fin k, x.1 ≠ x.2 ∧ s x ≠ 1), matrixWeight W c s = A ^ I.card := by
    have hset : (matrixBox I M).filter (fun s => ¬ ∃ x : Fin k × Fin k, x.1 ≠ x.2 ∧ s x ≠ 1) =
        Fintype.piFinset fun x : Fin k × Fin k =>
          if x.1 = x.2 ∧ x.1 ∈ I then Finset.Icc 1 M else {1} := by
      ext s
      simp only [matrixBox, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ x
        by_cases hx : x.1 = x.2
        · have := h1 x
          by_cases hxI : x.1 ∈ I
          · have hxI2 : x.2 ∈ I := hx ▸ hxI
            rw [ite_eq_left ⟨hxI, hxI2⟩] at this
            rw [ite_eq_left ⟨hx, hxI⟩]; exact this
          · rw [ite_eq_right (fun h => hxI h.1)] at this
            rw [ite_eq_right (fun h => hxI h.2)]; exact this
        · rw [ite_eq_right (fun h => hx h.1), Finset.mem_singleton]
          by_contra h3
          exact h2 ⟨x, hx, h3⟩
      · intro h
        refine ⟨fun x => ?_, ?_⟩
        · have := h x
          by_cases hx : x.1 = x.2 ∧ x.1 ∈ I
          · rw [ite_eq_left hx] at this
            rw [ite_eq_left ⟨hx.2, hx.1 ▸ hx.2⟩]; exact this
          · rw [ite_eq_right hx, Finset.mem_singleton] at this
            split_ifs with h3
            · rw [this, Finset.mem_Icc]
              refine ⟨le_rfl, ?_⟩
              have h4 := h (x.1, x.1)
              rw [ite_eq_left ⟨rfl, h3.1⟩, Finset.mem_Icc] at h4
              omega
            · rw [this]; exact Finset.mem_singleton_self 1
        · rintro ⟨x, hx, h3⟩
          have := h x
          rw [ite_eq_right (fun h => hx h.1), Finset.mem_singleton] at this
          exact h3 this
    have e1 : ∑ s ∈ Fintype.piFinset fun x : Fin k × Fin k =>
          (if x.1 = x.2 ∧ x.1 ∈ I then Finset.Icc 1 M else {1}), matrixWeight W c s =
        ∏ x : Fin k × Fin k, ∑ u ∈ (if x.1 = x.2 ∧ x.1 ∈ I then Finset.Icc 1 M else {1}),
          (if x.1 = x.2 then dualWeight W c u else dualWeight W c u ^ 2) := by
      rw [Finset.prod_univ_sum]
      rfl
    rw [hset, e1, ← hdiagprod]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x.1 = x.2
    · by_cases hxI : x.1 ∈ I
      · rw [ite_eq_left ⟨hx, hxI⟩, ite_eq_left ⟨hx, hxI⟩]
        simp only [hx, ite_true]
        rfl
      · rw [ite_eq_right (fun h => hxI h.2), ite_eq_right (fun h => hxI h.2), Finset.sum_singleton,
          ite_eq_left hx, dualWeight_one]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hx h.1), Finset.sum_singleton,
        ite_eq_right hx, dualWeight_one, one_pow]
  rw [mul_sub, mul_one]
  linarith

/-- **The kernel form is close to its diagonal.** Under the hypotheses of
`abs_sum_dualCoeff_mul_sub_diag_le`, with `K = sieveKernel c`, the sum
`∑_{r, t} (y_r / ∏ c*(rᵢ)) (y_t / ∏ c*(tᵢ)) K(r, t)` over entries in `[1, M]` satisfies the same
bound. -/
private theorem abs_sum_kernel_sub_diag_le {W k : ℕ} {c : ℕ → ℝ}
    (hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → 1 < c p) (M : ℕ) (I : Finset (Fin k))
    {y : (Fin k → ℕ) → ℝ} {Y : ℝ} (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r)
    (hyI : ∀ r, y r ≠ 0 → ∀ i ∉ I, r i = 1) (hY : ∀ r, |y r| ≤ Y) :
    |∑ r ∈ tupleBox k M, ∑ t ∈ tupleBox k M,
        (y r / ∏ i, ∏ᵖ p ∣ r i, (c p - 1)) *
          (y t / ∏ i, ∏ᵖ p ∣ t i, (c p - 1)) * sieveKernel c r t -
      ∑ r ∈ tupleBox k M, y r ^ 2 / ∏ i, ∏ᵖ p ∣ r i, (c p - 1)| ≤
      Y ^ 2 * ((∑ u ∈ Finset.Icc 1 M, dualWeight W c u) ^ I.card *
        ((1 + ∑ u ∈ Finset.Icc 2 M, dualWeight W c u ^ 2) ^ (k * k) - 1)) := by
  classical
  have hY0 : 0 ≤ Y := le_trans (abs_nonneg _) (hY 0)
  set fs : (Fin k → ℕ) → ℝ := fun r => ∏ i, (∏ᵖ p ∣ r i, (c p - 1)) with hfs
  set Bx := tupleBox k M with hBx
  set term : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun r t =>
    (y r / fs r) * (y t / fs t) * sieveKernel c r t with hterm
  have hfspos : ∀ r, IsSieveTuple W r → 0 < fs r := fun r hr =>
    Finset.prod_pos fun i _ => hr.prodPrimeFactors_pos hc i
  have hdiag : ∀ r, term r r = y r ^ 2 / fs r := by
    intro r
    by_cases h : y r = 0
    · simp [hterm, h]
    · have hr := hy r h
      have := hfspos r hr
      simp only [hterm]
      rw [sieveKernel_self c hr]
      change y r / fs r * (y r / fs r) * fs r = _
      field_simp
  have hsplit : ∑ r ∈ Bx, ∑ t ∈ Bx, term r t - ∑ r ∈ Bx, y r ^ 2 / fs r =
      ∑ r ∈ Bx, ∑ t ∈ Bx, if r = t then 0 else term r t := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h1 : ∑ t ∈ Bx, term r t = ∑ t ∈ Bx, (if r = t then term r t else 0) +
        ∑ t ∈ Bx, (if r = t then 0 else term r t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_ite_eq, ite_eq_left hr, hdiag r]
    ring
  set good : (Fin k → ℕ) × (Fin k → ℕ) → Prop := fun x =>
    IsSieveTuple W x.1 ∧ IsSieveTuple W x.2 ∧ (∀ i ∉ I, x.1 i = 1) ∧ (∀ i ∉ I, x.2 i = 1) ∧
      ∏ i, x.1 i = ∏ i, x.2 i ∧ x.1 ≠ x.2 with hgood
  set Φ : (Fin k → ℕ) × (Fin k → ℕ) → (Fin k × Fin k → ℕ) := fun z x =>
    Nat.gcd (z.1 x.1) (z.2 x.2) with hΦ
  have hpt : ∀ r t, |if r = t then 0 else term r t| ≤
      if good (r, t) then Y ^ 2 * matrixWeight W c (Φ (r, t)) else 0 := by
    intro r t
    have hnn : 0 ≤ if good (r, t) then Y ^ 2 * matrixWeight W c (Φ (r, t)) else 0 := by
      split_ifs
      · refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun x _ => ?_)
        split_ifs
        · exact dualWeight_nonneg hc _
        · exact sq_nonneg _
      · exact le_rfl
    by_cases hrt : r = t
    · rw [ite_eq_left hrt, abs_zero]; exact hnn
    rw [ite_eq_right hrt]
    by_cases hr0 : y r = 0
    · simp only [hterm, hr0, zero_div, zero_mul, abs_zero]; exact hnn
    by_cases ht0 : y t = 0
    · simp only [hterm, ht0, zero_div, zero_mul, mul_zero, abs_zero]; exact hnn
    have hr := hy r hr0
    have ht := hy t ht0
    by_cases heq : ∏ i, r i = ∏ i, t i
    · have hg : good (r, t) := ⟨hr, ht, hyI r hr0, hyI t ht0, heq, hrt⟩
      rw [ite_eq_left hg]
      have h1 := prod_gcd_div_eq_matrixWeight hc hr ht heq
      have h2 := abs_sieveKernel_of_prod_eq (c := c) (fun p hp hpW => (hc p hp hpW).le) hr ht heq
      have hfr := hfspos r hr
      have hft := hfspos t ht
      simp only [hterm]
      rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hfr, abs_of_pos hft, h2]
      have e1 : |y r| / fs r * (|y t| / fs t) *
          ∏ i, ∏ᵖ p ∣ Nat.gcd (r i) (t i), (c p - 1) =
          |y r| * |y t| * matrixWeight W c (Φ (r, t)) := by
        have h3 : matrixWeight W c (Φ (r, t)) =
            (∏ i, ∏ᵖ p ∣ Nat.gcd (r i) (t i), (c p - 1)) / (fs r * fs t) := h1.symm
        rw [h3]
        field_simp
      rw [e1, sq]
      refine mul_le_mul_of_nonneg_right (mul_le_mul (hY r) (hY t) (abs_nonneg _) hY0) ?_
      refine Finset.prod_nonneg fun x _ => ?_
      split_ifs
      · exact dualWeight_nonneg hc _
      · exact sq_nonneg _
    · simp only [hterm, sieveKernel_eq_zero c hr ht heq, mul_zero, abs_zero]; exact hnn
  have hmaps : ∀ z ∈ (Bx ×ˢ Bx).filter good,
      Φ z ∈ (matrixBox I M).filter (fun s => ∃ x : Fin k × Fin k, x.1 ≠ x.2 ∧ s x ≠ 1) := by
    rintro ⟨r, t⟩ hz
    rw [Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨hrB, htB⟩, hr, ht, hrI, htI, heq, hne⟩ := hz
    simp only at hrB htB hr ht hrI htI heq hne
    rw [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun x => ?_, ?_⟩
    · simp only [hΦ]
      have hr1 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hrB) x.1)
      split_ifs with hx
      · rw [Finset.mem_Icc]
        exact ⟨Nat.gcd_pos_of_pos_left _ hr1.1, le_trans (Nat.gcd_le_left _ hr1.1) hr1.2⟩
      · rw [Finset.mem_singleton]
        by_cases h1 : x.1 ∈ I
        · have h2 : x.2 ∉ I := fun h => hx ⟨h1, h⟩
          rw [htI _ h2, Nat.gcd_one_right]
        · rw [hrI _ h1, Nat.gcd_one_left]
    · by_contra hcon
      push Not at hcon
      apply hne
      funext i
      have h1 := eq_prod_gcd_of_dvd_prod (n := r i) (t := t) (fun i j hij => ht.coprime hij)
        (heq ▸ Finset.dvd_prod_of_mem r (Finset.mem_univ i))
      have h2 := eq_prod_gcd_of_dvd_prod (n := t i) (t := r) (fun i j hij => hr.coprime hij)
        (heq ▸ Finset.dvd_prod_of_mem t (Finset.mem_univ i))
      have h3 : ∏ j, Nat.gcd (r i) (t j) = Nat.gcd (r i) (t i) :=
        Finset.prod_eq_single i (fun j _ hj => hcon (i, j) hj.symm)
          (fun h => absurd (Finset.mem_univ i) h)
      have h4 : ∏ j, Nat.gcd (t i) (r j) = Nat.gcd (t i) (r i) :=
        Finset.prod_eq_single i (fun j _ hj => by
          rw [Nat.gcd_comm]; exact hcon (j, i) hj) (fun h => absurd (Finset.mem_univ i) h)
      rw [h1, h2, h3, h4, Nat.gcd_comm]
  have hinj : Set.InjOn Φ (((Bx ×ˢ Bx).filter good : Finset _) :
      Set ((Fin k → ℕ) × (Fin k → ℕ))) := by
    rintro ⟨r, t⟩ hz ⟨r', t'⟩ hz' hΦΦ
    rw [Finset.mem_coe, Finset.mem_filter] at hz hz'
    obtain ⟨-, hr, ht, -, -, heq, -⟩ := hz
    obtain ⟨-, hr', ht', -, -, heq', -⟩ := hz'
    simp only at hr ht heq hr' ht' heq'
    have hij : ∀ i j, Nat.gcd (r i) (t j) = Nat.gcd (r' i) (t' j) := fun i j =>
      congrFun hΦΦ (i, j)
    have h1 : r = r' := by
      funext i
      rw [eq_prod_gcd_of_dvd_prod (n := r i) (t := t) (fun i j hij => ht.coprime hij)
        (heq ▸ Finset.dvd_prod_of_mem r (Finset.mem_univ i)),
        eq_prod_gcd_of_dvd_prod (n := r' i) (t := t')
        (fun i j hij => ht'.coprime hij) (heq' ▸ Finset.dvd_prod_of_mem r' (Finset.mem_univ i))]
      exact Finset.prod_congr rfl fun j _ => hij i j
    have h2 : t = t' := by
      funext i
      rw [eq_prod_gcd_of_dvd_prod (n := t i) (t := r) (fun i j hij => hr.coprime hij)
        (heq ▸ Finset.dvd_prod_of_mem t (Finset.mem_univ i)),
        eq_prod_gcd_of_dvd_prod (n := t' i) (t := r')
        (fun i j hij => hr'.coprime hij) (heq' ▸ Finset.dvd_prod_of_mem t' (Finset.mem_univ i))]
      exact Finset.prod_congr rfl fun j _ => by
        rw [Nat.gcd_comm, hij j i, Nat.gcd_comm]
    rw [h1, h2]
  change |∑ r ∈ Bx, ∑ t ∈ Bx, term r t - ∑ r ∈ Bx, y r ^ 2 / fs r| ≤ _
  rw [hsplit]
  calc |∑ r ∈ Bx, ∑ t ∈ Bx, if r = t then 0 else term r t|
      ≤ ∑ r ∈ Bx, ∑ t ∈ Bx, |if r = t then 0 else term r t| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ r ∈ Bx, ∑ t ∈ Bx,
          if good (r, t) then Y ^ 2 * matrixWeight W c (Φ (r, t)) else 0 :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => hpt r t
    _ = Y ^ 2 * ∑ z ∈ (Bx ×ˢ Bx).filter good, matrixWeight W c (Φ z) := by
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.mul_sum]
    _ = Y ^ 2 * ∑ s ∈ ((Bx ×ˢ Bx).filter good).image Φ, matrixWeight W c s := by
        rw [Finset.sum_image hinj]
    _ ≤ Y ^ 2 * ∑ s ∈ (matrixBox I M).filter
          (fun s => ∃ x : Fin k × Fin k, x.1 ≠ x.2 ∧ s x ≠ 1), matrixWeight W c s := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => ?_
        · intro s hs
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
          exact hmaps z hz
        · refine Finset.prod_nonneg fun x _ => ?_
          split_ifs
          · exact dualWeight_nonneg hc _
          · exact sq_nonneg _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_matrixWeight_le hc I M) (sq_nonneg _)

/-- **Diagonalisation of the sieve's quadratic form.** Put `c(n) = ∏_{p ∣ n} c(p)` and
`c*(n) = ∏_{p ∣ n} (c(p) - 1)`. Let `c(p) > 1` for the primes `p ∤ W`, let `y` be supported on sieve
tuples for `W` whose entries off `I` are `1`, let `|y| ≤ Y`, and let `λ = dualCoeff W c M y`. The
sum of `λ_d λ_e / ∏ c([dᵢ, eᵢ])` over the pairs with entries in `[1, M]` and with `dᵢ`, `eⱼ` coprime
for `i ≠ j` differs from `∑_r y_r² / ∏ c*(rᵢ)`, where the entries of `r` run over `[1, M]`, by at
most `Y² A^{|I|} ((1 + T)^{k²} - 1)`, where `A = ∑_{u ≤ M} 1/c*(u)` and `T = ∑_{2 ≤ u ≤ M} 1/c*(u)²`
run over the squarefree `u` coprime to `W`. -/
theorem abs_sum_dualCoeff_mul_sub_diag_le {W k : ℕ} {c : ℕ → ℝ}
    (hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → 1 < c p) (M : ℕ) (I : Finset (Fin k))
    {y : (Fin k → ℕ) → ℝ} {Y : ℝ} (hy : ∀ r, y r ≠ 0 → IsSieveTuple W r)
    (hyI : ∀ r, y r ≠ 0 → ∀ i ∉ I, r i = 1) (hY : ∀ r, |y r| ≤ Y) :
    |∑ d ∈ tupleBox k M, ∑ e ∈ tupleBox k M, (if CrossCoprime d e then
          dualCoeff W c M y d * dualCoeff W c M y e / ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), c p
        else 0) -
      ∑ r ∈ tupleBox k M, y r ^ 2 / ∏ i, ∏ᵖ p ∣ r i, (c p - 1)| ≤
      Y ^ 2 * ((∑ u ∈ Finset.Icc 1 M, dualWeight W c u) ^ I.card *
        ((1 + ∑ u ∈ Finset.Icc 2 M, dualWeight W c u ^ 2) ^ (k * k) - 1)) := by
  rw [sum_dualCoeff_mul_eq hc M hy]
  exact abs_sum_kernel_sub_diag_le hc M I hy hyI hY

theorem squarefree_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  have hd0 := hd.ne_zero
  have he0 := he.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero hd0 he0)]
  intro p
  rw [Nat.factorization_lcm hd0 he0, Finsupp.sup_apply]
  exact sup_le ((Nat.squarefree_iff_factorization_le_one hd0).mp hd p)
    ((Nat.squarefree_iff_factorization_le_one he0).mp he p)

theorem prodPrimeFactors_natCast {n : ℕ} (hn : Squarefree n) : ∏ᵖ p ∣ n, (p : ℝ) = n := by
  rw [prodPrimeFactors_apply hn.ne_zero, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

theorem prodPrimeFactors_sub_one {n : ℕ} (hn : Squarefree n) :
    ∏ᵖ p ∣ n, ((p : ℝ) - 1) = Nat.totient n := by
  rw [prodPrimeFactors_apply hn.ne_zero, totient_eq_prod_primeFactors_of_squarefree hn]

/-- **`dualWeight` for `c(p) = p` is `sqfreeWeight`.** -/
private theorem dualWeight_natCast (W n : ℕ) :
    dualWeight W (fun p => (p : ℝ)) n = sqfreeWeight W n := by
  unfold dualWeight sqfreeWeight
  split_ifs with h
  · rw [prodPrimeFactors_sub_one h.1]
  · rfl

theorem lamCoeff_eq_dualCoeff (W : ℕ) {k : ℕ} (F : (Fin k → ℝ) → ℝ) (R : ℝ) (d : Fin k → ℕ) :
    lamCoeff W F R d = dualCoeff W (fun p => (p : ℝ)) ⌊R⌋₊ (yCoeff W F R) d := by
  unfold lamCoeff dualCoeff
  split_ifs with hd
  · congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [prodPrimeFactors_natCast (hd.squarefree i)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · by_cases hr : yCoeff W F R r = 0
        · rw [hr, zero_div, zero_div]
        · congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [prodPrimeFactors_sub_one ((isSieveTuple_of_yCoeff_ne_zero hr).squarefree i)]
      · rfl
  · rfl

/-- **The main term against the diagonal sum.** If `|F| ≤ B`, the main term `mainTermOne W F R` is
within `B² A^k ((1 + T)^{k²} - 1)` of `∑_u y_u² / ∏ φ(uᵢ)`, where `u` runs over the tuples with
`1 ≤ uᵢ ≤ R`, `y_u = yCoeff W F R u`, and `A` and `T` are as in `abs_mainTermOne_sub_le`. -/
private theorem abs_mainTermOne_sub_yCoeff_le {k : ℕ} (W : ℕ) (F : (Fin k → ℝ) → ℝ) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) (R : ℝ) :
    |mainTermOne W F R -
        ∑ u ∈ tupleBox k ⌊R⌋₊, yCoeff W F R u ^ 2 / ∏ i, (Nat.totient (u i) : ℝ)| ≤
      B ^ 2 * sqfreeTotientSum W ⌊R⌋₊ ^ k *
        ((1 + sqfreeTotientSqTail W ⌊R⌋₊) ^ (k * k) - 1) := by
  have hc : ∀ p : ℕ, p.Prime → ¬ p ∣ W → (1 : ℝ) < (fun p : ℕ => (p : ℝ)) p := fun p hp _ => by
    simp only
    exact_mod_cast hp.one_lt
  have hy : ∀ r, yCoeff W F R r ≠ 0 → IsSieveTuple W r := fun r => isSieveTuple_of_yCoeff_ne_zero
  have h1 : mainTermOne W F R = ∑ d ∈ tupleBox k ⌊R⌋₊, ∑ e ∈ tupleBox k ⌊R⌋₊,
      (if CrossCoprime d e then
        dualCoeff W (fun p => (p : ℝ)) ⌊R⌋₊ (yCoeff W F R) d *
          dualCoeff W (fun p => (p : ℝ)) ⌊R⌋₊ (yCoeff W F R) e /
            ∏ i, ∏ᵖ p ∣ Nat.lcm (d i) (e i), (p : ℝ) else 0) := by
    unfold mainTermOne
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [← lamCoeff_eq_dualCoeff, ← lamCoeff_eq_dualCoeff]
      by_cases hd : lamCoeff W F R d = 0
      · simp [hd]
      by_cases he : lamCoeff W F R e = 0
      · simp [he]
      have hds := isSieveTuple_of_lamCoeff_ne_zero hd
      have hes := isSieveTuple_of_lamCoeff_ne_zero he
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [prodPrimeFactors_natCast (squarefree_lcm (hds.squarefree i) (hes.squarefree i))]
    · rfl
  have h2 : ∑ u ∈ tupleBox k ⌊R⌋₊, yCoeff W F R u ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) =
      ∑ u ∈ tupleBox k ⌊R⌋₊, yCoeff W F R u ^ 2 /
        ∏ i, ∏ᵖ p ∣ u i, ((p : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : yCoeff W F R u = 0
    · simp [hu]
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [prodPrimeFactors_sub_one ((isSieveTuple_of_yCoeff_ne_zero hu).squarefree i)]
  have h3 := abs_sum_dualCoeff_mul_sub_diag_le (c := fun p : ℕ => (p : ℝ)) hc ⌊R⌋₊ Finset.univ hy
    (fun r _ i hi => absurd (Finset.mem_univ i) hi) (abs_yCoeff_le hB R)
  rw [h1, h2]
  refine h3.trans (le_of_eq ?_)
  simp only [dualWeight_natCast, Finset.card_univ, Fintype.card_fin]
  unfold sqfreeTotientSum sqfreeTotientSqTail
  ring

/- Dropping the coprimality of the coordinates. If `|F| ≤ B`, the sums over the tuples with
`1 ≤ uᵢ ≤ R` of `y_u² / ∏ φ(uᵢ)`, where `y_u = yCoeff W F R u`, and of
`∏ᵢ (μ(uᵢ)² 1_{(uᵢ, W) = 1} / φ(uᵢ)) F(log u₁ / log R, …, log u_k / log R)²` differ by at most
`B² k² T A^k`, with `A` and `T` as in `abs_mainTermOne_sub_le`. -/
theorem abs_sum_yCoeff_sq_sub_le {k : ℕ} (W : ℕ) (F : (Fin k → ℝ) → ℝ) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) (R : ℝ) :
    |∑ u ∈ tupleBox k ⌊R⌋₊, yCoeff W F R u ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) -
        ∑ u ∈ tupleBox k ⌊R⌋₊,
          (∏ i, sqfreeWeight W (u i)) * F (fun i => Real.log (u i) / Real.log R) ^ 2| ≤
      B ^ 2 * (k * k) * sqfreeTotientSqTail W ⌊R⌋₊ * sqfreeTotientSum W ⌊R⌋₊ ^ k := by
  classical
  set M := ⌊R⌋₊ with hM
  set Bx := tupleBox k M with hBx
  set t : (Fin k → ℕ) → (Fin k → ℝ) := fun u i => Real.log (u i) / Real.log R with ht
  set wt : (Fin k → ℕ) → ℝ := fun u => ∏ i, sqfreeWeight W (u i) with hwt
  have hwt0 : ∀ u, 0 ≤ wt u := fun u => Finset.prod_nonneg fun i _ => sqfreeWeight_nonneg W _
  -- bad tuples
  set bad : (Fin k → ℕ) → Prop := fun u => ¬ IsSieveTuple W u with hbad
  have hterm : ∀ u, yCoeff W F R u ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) - wt u * F (t u) ^ 2 =
      if bad u then -(wt u * F (t u) ^ 2) else 0 := by
    intro u
    by_cases hu : IsSieveTuple W u
    · have hbu : ¬ bad u := fun h => h hu
      rw [ite_eq_right hbu]
      have hwu : wt u = ∏ i, 1 / (Nat.totient (u i) : ℝ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold sqfreeWeight
        rw [ite_eq_left ⟨hu.squarefree i, hu.coprime_W i⟩]
      rw [hwu, yCoeff, ite_eq_left hu, Finset.prod_div_distrib, Finset.prod_const_one]
      simp only [ht]
      ring
    · have hbu : bad u := hu
      rw [ite_eq_left hbu, yCoeff, ite_eq_right hu]
      ring
  set A := sqfreeTotientSum W M with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun u _ => sqfreeWeight_nonneg W u
  set T := sqfreeTotientSqTail W M with hT
  set Ps := (Finset.Icc 2 M).filter (fun p => p.Prime ∧ Nat.Coprime p W) with hPs
  -- the indicator of a common prime factor
  set ind : (Fin k → ℕ) → ℝ := fun u => ∑ i, ∑ j, ∑ p ∈ Ps,
    if i ≠ j ∧ p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0 with hind
  have hind0 : ∀ u, 0 ≤ ind u := fun u =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun p _ => by
      split_ifs <;> norm_num
  have hbad1 : ∀ u ∈ Bx, bad u → wt u ≠ 0 → 1 ≤ ind u := by
    intro u hu hb hw
    have hall : ∀ i, Squarefree (u i) ∧ Nat.Coprime (u i) W := by
      intro i
      by_contra hc
      apply hw
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      unfold sqfreeWeight
      rw [ite_eq_right hc]
    -- not pairwise coprime
    have hnot : ∃ i j, i ≠ j ∧ ¬ Nat.Coprime (u i) (u j) := by
      by_contra hc
      push Not at hc
      apply hb
      refine ⟨Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij =>
        Nat.coprime_iff_isRelPrime.mp (hc i j hij)) fun i _ => (hall i).1,
        Nat.Coprime.prod_left fun i _ => (hall i).2⟩
    obtain ⟨i, j, hij, hcop⟩ := hnot
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hpPs : p ∈ Ps := by
      rw [hPs, Finset.mem_filter, Finset.mem_Icc]
      have hui := (Fintype.mem_piFinset.mp hu) i
      rw [Finset.mem_Icc] at hui
      refine ⟨⟨hp.two_le, le_trans (Nat.le_of_dvd (by omega) hpi) hui.2⟩, hp,
        Nat.Coprime.coprime_dvd_left hpi (hall i).2⟩
    have h1 : (1 : ℝ) ≤ ∑ q ∈ Ps, if i ≠ j ∧ q ∣ u i ∧ q ∣ u j then (1 : ℝ) else 0 := by
      have := Finset.single_le_sum (f := fun q => if i ≠ j ∧ q ∣ u i ∧ q ∣ u j then (1 : ℝ) else 0)
        (fun q _ => by split_ifs <;> norm_num) hpPs
      rwa [ite_eq_left ⟨hij, hpi, hpj⟩] at this
    have h2 : (∑ q ∈ Ps, if i ≠ j ∧ q ∣ u i ∧ q ∣ u j then (1 : ℝ) else 0) ≤
        ∑ j', ∑ q ∈ Ps, if i ≠ j' ∧ q ∣ u i ∧ q ∣ u j' then (1 : ℝ) else 0 :=
      Finset.single_le_sum (f := fun j' => ∑ q ∈ Ps, if i ≠ j' ∧ q ∣ u i ∧ q ∣ u j' then (1 : ℝ)
        else 0) (fun j' _ => Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num)
        (Finset.mem_univ j)
    have h3 : (∑ j', ∑ q ∈ Ps, if i ≠ j' ∧ q ∣ u i ∧ q ∣ u j' then (1 : ℝ) else 0) ≤ ind u :=
      Finset.single_le_sum (f := fun i' => ∑ j', ∑ q ∈ Ps,
        if i' ≠ j' ∧ q ∣ u i' ∧ q ∣ u j' then (1 : ℝ) else 0)
        (fun i' _ => Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun q _ => by
          split_ifs <;> norm_num) (Finset.mem_univ i)
    linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  -- pointwise bound for the indicator
  have hpt : ∀ u ∈ Bx, |if bad u then -(wt u * F (t u) ^ 2) else 0| ≤ B ^ 2 * (wt u * ind u) := by
    intro u hu
    split_ifs with hb
    · rw [abs_neg, abs_of_nonneg (mul_nonneg (hwt0 u) (sq_nonneg _))]
      have hF2 : F (t u) ^ 2 ≤ B ^ 2 := by
        have := hB (t u)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      by_cases hw : wt u = 0
      · rw [hw]; simp
      · have hi := hbad1 u hu hb hw
        calc wt u * F (t u) ^ 2 ≤ wt u * B ^ 2 := mul_le_mul_of_nonneg_left hF2 (hwt0 u)
          _ = B ^ 2 * (wt u * 1) := by ring
          _ ≤ B ^ 2 * (wt u * ind u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (hwt0 u)) (sq_nonneg B)
    · simp only [abs_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hwt0 u) (hind0 u))
  -- the mass of the tuples with `p` dividing the entries `i` and `j`
  have hpr : ∀ p ∈ Ps, (1 : ℝ) < p := fun p hp => by
    rw [hPs, Finset.mem_filter] at hp
    exact_mod_cast hp.2.1.one_lt
  have hmass : ∀ i j : Fin k, ∀ p ∈ Ps, ∑ u ∈ Bx, wt u * (if i ≠ j ∧ p ∣ u i ∧ p ∣ u j then
      (1 : ℝ) else 0) ≤ A ^ k * (1 / ((p : ℝ) - 1)) ^ 2 := by
    intro i j p hp
    have hpp : p.Prime := by rw [hPs, Finset.mem_filter] at hp; exact hp.2.1
    have hp0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith [hpr p hp]
    by_cases hij : i = j
    · simp only [hij, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero,
        Finset.sum_const_zero]
      positivity
    set Sx : Fin k → Finset ℕ := fun l => if l = i ∨ l = j then
      (Finset.Icc 1 M).filter (fun v => p ∣ v) else Finset.Icc 1 M with hSx
    have hset : ∑ u ∈ Bx, wt u * (if i ≠ j ∧ p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) =
        ∑ u ∈ Fintype.piFinset Sx, wt u := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [hBx, tupleBox, Finset.mem_filter, Fintype.mem_piFinset, hSx]
      constructor
      · rintro ⟨hu, -, hpi, hpj⟩ l
        split_ifs with hl
        · rcases hl with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu _, hpi⟩
          · exact Finset.mem_filter.mpr ⟨hu _, hpj⟩
        · exact hu l
      · intro hu
        refine ⟨fun l => ?_, hij, ?_, ?_⟩
        · have := hu l
          split_ifs at this
          · exact (Finset.mem_filter.mp this).1
          · exact this
        · have := hu i
          rw [ite_eq_left (Or.inl rfl)] at this
          exact (Finset.mem_filter.mp this).2
        · have := hu j
          rw [ite_eq_left (Or.inr rfl)] at this
          exact (Finset.mem_filter.mp this).2
    rw [hset, hwt]
    simp only
    rw [← Finset.prod_univ_sum]
    have hmass := sum_sqfreeWeight_dvd_le (W := W) (M := M) hpp
    have hmassA : ∑ v ∈ (Finset.Icc 1 M).filter (fun v => p ∣ v), sqfreeWeight W v ≤ A := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun v _ _ => sqfreeWeight_nonneg W v
    calc ∏ l, ∑ v ∈ Sx l, sqfreeWeight W v
        ≤ ∏ l, (A * (if l = i then 1 / ((p : ℝ) - 1) else 1) *
            (if l = j then 1 / ((p : ℝ) - 1) else 1)) := by
          refine Finset.prod_le_prod₀ (fun l _ => Finset.sum_nonneg fun v _ =>
            sqfreeWeight_nonneg W v) fun l _ => ?_
          simp only [hSx]
          by_cases hli : l = i
          · subst hli
            rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right hij]
            calc _ ≤ A / ((p : ℝ) - 1) := hmass
              _ = _ := by ring
          · by_cases hlj : l = j
            · subst hlj
              rw [ite_eq_left (Or.inr rfl), ite_eq_right hli, ite_eq_left rfl]
              calc _ ≤ A / ((p : ℝ) - 1) := hmass
                _ = _ := by ring
            · rw [ite_eq_right (by tauto), ite_eq_right hli, ite_eq_right hlj, mul_one, mul_one, hA]
              exact le_rfl
      _ = A ^ k * (1 / ((p : ℝ) - 1)) ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Finset.prod_ite_eq' Finset.univ i,
            Finset.prod_ite_eq' Finset.univ j]
          simp only [Finset.mem_univ, ite_true]
          ring
  have hPsT : ∑ p ∈ Ps, (1 / ((p : ℝ) - 1)) ^ 2 ≤ T :=
    sum_inv_sub_one_sq_le_sqfreeTotientSqTail W M
  have hswap : ∑ u ∈ Bx, wt u * ind u = ∑ i, ∑ j, ∑ p ∈ Ps, ∑ u ∈ Bx,
      wt u * (if i ≠ j ∧ p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) := by
    simp only [hind, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  calc |∑ u ∈ Bx, yCoeff W F R u ^ 2 / ∏ i, (Nat.totient (u i) : ℝ) -
        ∑ u ∈ Bx, (∏ i, sqfreeWeight W (u i)) * F (fun i => Real.log (u i) / Real.log R) ^ 2|
      = |∑ u ∈ Bx, (if bad u then -(wt u * F (t u) ^ 2) else 0)| := by
        rw [← Finset.sum_sub_distrib]
        exact congrArg abs (Finset.sum_congr rfl fun u _ => hterm u)
    _ ≤ ∑ u ∈ Bx, |if bad u then -(wt u * F (t u) ^ 2) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Bx, B ^ 2 * (wt u * ind u) := Finset.sum_le_sum hpt
    _ = B ^ 2 * ∑ i, ∑ j, ∑ p ∈ Ps, ∑ u ∈ Bx,
          wt u * (if i ≠ j ∧ p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ B ^ 2 * ∑ _i : Fin k, ∑ _j : Fin k, ∑ p ∈ Ps, A ^ k * (1 / ((p : ℝ) - 1)) ^ 2 := by
        gcongr with i _ j _ p hp
        exact hmass i j p hp
    _ = B ^ 2 * (k * k) * A ^ k * ∑ p ∈ Ps, (1 / ((p : ℝ) - 1)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ ≤ B ^ 2 * (k * k) * A ^ k * T := by gcongr
    _ = B ^ 2 * (k * k) * T * A ^ k := by ring

/-- **The main term of the sum of the sieve weights.** If `|F| ≤ B`, the main term
`mainTermOne W F R` is within `B² A^k ((1 + T)^{k²} - 1 + k² T)` of
`∑_u ∏ᵢ (μ(uᵢ)² 1_{(uᵢ, W) = 1} / φ(uᵢ)) F(log u₁ / log R, …, log u_k / log R)²`, where `u` runs
over the tuples with `1 ≤ uᵢ ≤ R`, `A = ∑_{u ≤ R} μ(u)² 1_{(u, W) = 1} / φ(u)` and
`T = ∑_{2 ≤ s ≤ R} μ(s)² 1_{(s, W) = 1} / φ(s)²`. -/
theorem abs_mainTermOne_sub_le {k : ℕ} (W : ℕ) (F : (Fin k → ℝ) → ℝ) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) (R : ℝ) :
    |mainTermOne W F R - ∑ u ∈ tupleBox k ⌊R⌋₊,
          (∏ i, sqfreeWeight W (u i)) * F (fun i => Real.log (u i) / Real.log R) ^ 2| ≤
      B ^ 2 * sqfreeTotientSum W ⌊R⌋₊ ^ k * ((1 + sqfreeTotientSqTail W ⌊R⌋₊) ^ (k * k) - 1 +
        k * k * sqfreeTotientSqTail W ⌊R⌋₊) := by
  refine (abs_sub_le _ _ _).trans ((add_le_add (abs_mainTermOne_sub_yCoeff_le W F hB R)
    (abs_sum_yCoeff_sq_sub_le W F hB R)).trans (le_of_eq ?_))
  ring

end MathlibExt.NumberTheory.MaynardSieve
