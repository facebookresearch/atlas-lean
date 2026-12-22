/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Partial sums of the reciprocal of Euler's totient function

Euler's product gives $k/\varphi(k) = \prod_{p \mid k} (1 + (p-1)^{-1})$; expanding the product
over subsets of the prime factors of $k$ and using $\sqrt p \le p - 1$ for odd primes $p$ gives
$k/\varphi(k) \le \sum_{d \mid k} \sqrt 2/\sqrt d$. Exchanging the order of summation,
$\sum_{k \le K} 1/\varphi(k) \le \sqrt 2\,(1 + \log K) \sum_{d \ge 1} d^{-3/2}$.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapter 28)][davenport1980multiplicative]
-/

@[expose] public section

open Finset

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

/-- For a prime $p$, $\sqrt p/(p-1) \le 1$ if $p \ne 2$, and $\sqrt p/(p-1) \le \sqrt 2$ if
$p = 2$. -/
private theorem sqrt_div_pred_le {p : ℕ} (hp : p.Prime) :
    Real.sqrt p / ((p : ℝ) - 1) ≤ if p = 2 then Real.sqrt 2 else 1 := by
  by_cases h2 : p = 2
  · subst h2; norm_num
  · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (lt_of_le_of_ne hp.two_le (Ne.symm h2))
    simp only [h2, ↓reduceIte]
    rw [ div_le_one (by linarith), Real.sqrt_le_left (by linarith)]
    nlinarith

/-- For a finite set $t$ of primes,
$\prod_{p \in t} (p-1)^{-1} \le \sqrt 2/\sqrt{\prod_{p \in t} p}$. -/
private theorem prod_inv_pred_le {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, ((p : ℝ) - 1)⁻¹ ≤ Real.sqrt 2 / Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ) := by
  have hpos : ∀ p ∈ t, (0 : ℝ) < (p : ℝ) - 1 := fun p hp => by
    have := (ht p hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have hsq : 0 < Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp => (ht p hp).ne_zero)
  rw [le_div_iff₀ hsq, Nat.cast_prod, Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p),
    ← prod_mul_distrib]
  calc ∏ p ∈ t, ((p : ℝ) - 1)⁻¹ * Real.sqrt p
      ≤ ∏ p ∈ t, (if p = 2 then Real.sqrt 2 else 1) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have hp0 : (0 : ℝ) < p := by exact_mod_cast (ht p hp).pos
          exact (mul_pos (inv_pos.mpr (hpos p hp)) (Real.sqrt_pos.mpr hp0)).le
        rw [inv_mul_eq_div]
        exact sqrt_div_pred_le (ht p hp)
    _ = if 2 ∈ t then Real.sqrt 2 else 1 := prod_ite_eq' t 2 (fun _ => Real.sqrt 2)
    _ ≤ Real.sqrt 2 := by
        split_ifs
        · exact le_rfl
        · exact Real.one_lt_sqrt_two.le

/-- For $k \ne 0$, $1/\varphi(k) \le k^{-1} \sum_{d \mid k} \sqrt 2/\sqrt d$, from
$k/\varphi(k) = \prod_{p \mid k} (1 + (p-1)^{-1})$. -/
private theorem inv_totient_le {k : ℕ} (hk : k ≠ 0) :
    (1 : ℝ) / k.totient ≤ (1 / k) * ∑ d ∈ k.divisors, Real.sqrt 2 / Real.sqrt d := by
  set P := k.primeFactors
  have hφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hP : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) - 1 := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have hform : (k.totient : ℝ) * ∏ p ∈ P, (p : ℝ) = k * ∏ p ∈ P, ((p : ℝ) - 1) := by
    have h := Nat.totient_mul_prod_primeFactors k
    have h' : ((k.totient * ∏ p ∈ P, p : ℕ) : ℝ) = ((k * ∏ p ∈ P, (p - 1) : ℕ) : ℝ) := by
      rw [h]
    push_cast at h'
    rw [h']
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hratio : (k : ℝ) / k.totient = ∏ p ∈ P, (1 + ((p : ℝ) - 1)⁻¹) := by
    have hne : ∏ p ∈ P, ((p : ℝ) - 1) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne'
    have h1 : (k : ℝ) / k.totient = (∏ p ∈ P, (p : ℝ)) / ∏ p ∈ P, ((p : ℝ) - 1) := by
      rw [div_eq_div_iff hφ.ne' hne]
      linarith [hform]
    rw [h1, ← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have := (hP p hp).ne'
    field_simp
    ring
  have hsub : ∏ p ∈ P, (1 + ((p : ℝ) - 1)⁻¹) ≤
      ∑ d ∈ k.divisors, Real.sqrt 2 / Real.sqrt d := by
    rw [prod_one_add]
    have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (P.powerset : Set (Finset ℕ)) := by
      intro s hs t ht hst
      have hs' : ∀ p ∈ s, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
      have ht' : ∀ p ∈ t, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
      rw [← Nat.primeFactors_prod hs', ← Nat.primeFactors_prod ht']
      exact congrArg Nat.primeFactors hst
    calc ∑ t ∈ P.powerset, ∏ p ∈ t, ((p : ℝ) - 1)⁻¹
        ≤ ∑ t ∈ P.powerset, Real.sqrt 2 / Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ) :=
          sum_le_sum fun t ht => prod_inv_pred_le fun p hp =>
            Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
      _ = ∑ d ∈ P.powerset.image (fun t => ∏ p ∈ t, p), Real.sqrt 2 / Real.sqrt d :=
          (sum_image (f := fun d : ℕ => Real.sqrt 2 / Real.sqrt d) hinj).symm
      _ ≤ ∑ d ∈ k.divisors, Real.sqrt 2 / Real.sqrt d := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro d hd
            obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
            rw [Nat.mem_divisors]
            refine ⟨dvd_trans (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht))
              (Nat.prod_primeFactors_dvd k), hk⟩
          · intro d _ _
            positivity
  calc (1 : ℝ) / k.totient = (1 / k) * ((k : ℝ) / k.totient) := by field_simp
    _ ≤ _ := by
        rw [hratio]
        exact mul_le_mul_of_nonneg_left hsub (by positivity)

/-- $\sum_{k \le K,\ d \mid k} 1/k \le d^{-1}(1 + \log K)$ for $d \ge 1$. -/
private theorem sum_filter_dvd_inv_le (K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ (Icc 1 K).filter (d ∣ ·), (1 : ℝ) / k ≤ (1 / d) * (1 + Real.log K) := by
  have hsub : (Icc 1 K).filter (d ∣ ·) ⊆ (Icc 1 K).image (d * ·) := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hkK⟩, m, rfl⟩ := hk
    refine mem_image.mpr ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    · nlinarith
  have hinj : Set.InjOn (d * ·) (Icc 1 K : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left hd h
  calc ∑ k ∈ (Icc 1 K).filter (d ∣ ·), (1 : ℝ) / k
      ≤ ∑ k ∈ (Icc 1 K).image (d * ·), (1 : ℝ) / k :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ m ∈ Icc 1 K, (1 / d : ℝ) * (1 / m) := by
        rw [sum_image hinj]
        refine sum_congr rfl fun m _ => ?_
        push_cast
        rw [one_div_mul_one_div]
    _ = (1 / d) * (harmonic K : ℝ) := by
        rw [← mul_sum, harmonic_eq_sum_Icc]
        push_cast
        simp only [one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by positivity)

/-- **Partial sums of $1/\varphi$.** There is a constant $C > 0$ such that for every natural
number $K$, $\sum_{1 \le k \le K} 1/\varphi(k) \le C (1 + \log K)$, where $\varphi$ is Euler's
totient function.

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]; the argument through $\sqrt p \le p - 1$ is
derived here. -/
theorem sum_inv_totient_le : ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k.totient ≤ C * (1 + Real.log K) := by
  set f : ℕ → ℝ := fun n => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ with hf
  have hfs : Summable f := Real.summable_nat_rpow_inv.mpr (by norm_num)
  set S := ∑' n, f n
  have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨1 + Real.sqrt 2 * S, by positivity, fun K => ?_⟩
  have hlog : 0 ≤ 1 + Real.log K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp
    · have : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast h)
      linarith
  have hswap : ∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * ∑ d ∈ k.divisors, Real.sqrt 2 / Real.sqrt d =
      ∑ d ∈ Icc 1 K, Real.sqrt 2 / Real.sqrt d *
        ∑ k ∈ (Icc 1 K).filter (d ∣ ·), (1 : ℝ) / k := by
    have hmem : ∀ k d, k ∈ Icc 1 K ∧ d ∈ k.divisors ↔
        k ∈ (Icc 1 K).filter (d ∣ ·) ∧ d ∈ Icc 1 K := by
      intro k d
      simp only [mem_Icc, Nat.mem_divisors, mem_filter]
      constructor
      · rintro ⟨⟨hk1, hkK⟩, hdk, -⟩
        have := Nat.le_of_dvd (by omega) hdk
        have : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk (by omega)
        exact ⟨⟨⟨hk1, hkK⟩, hdk⟩, by omega, by omega⟩
      · rintro ⟨⟨⟨hk1, hkK⟩, hdk⟩, -⟩
        exact ⟨⟨hk1, hkK⟩, hdk, by omega⟩
    simp_rw [mul_sum]
    rw [Finset.sum_comm' hmem]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  calc ∑ k ∈ Icc 1 K, (1 : ℝ) / k.totient
      ≤ ∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * ∑ d ∈ k.divisors, Real.sqrt 2 / Real.sqrt d :=
        sum_le_sum fun k hk => inv_totient_le (by simp at hk; omega)
    _ = _ := hswap
    _ ≤ ∑ d ∈ Icc 1 K, Real.sqrt 2 / Real.sqrt d * ((1 / d) * (1 + Real.log K)) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
          (sum_filter_dvd_inv_le K (by simp at hd; omega)) (by positivity)
    _ = (1 + Real.log K) * (Real.sqrt 2 * ∑ d ∈ Icc 1 K, f d) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun d hd => ?_
        have hd0 : (0 : ℝ) < d := by simp at hd; exact_mod_cast (by omega : 0 < d)
        have h32 : (d : ℝ) ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd0, Real.rpow_one,
            Real.sqrt_eq_rpow]
        rw [hf]
        simp only
        rw [h32]
        have := Real.sqrt_pos.mpr hd0
        field_simp
    _ ≤ (1 + Real.log K) * (Real.sqrt 2 * S) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hlog
        exact hfs.sum_le_tsum _ fun n _ => by positivity
    _ ≤ (1 + Real.sqrt 2 * S) * (1 + Real.log K) := by nlinarith

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
