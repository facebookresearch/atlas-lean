/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.ArithmeticFunction.PrimitiveNondeficient
public import MathlibExt.NumberTheory.EulerPrime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.AbundancyIndexDiv
import MathlibExt.NumberTheory.ArithmeticFunction.AbundancySupDivIndex
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeProduct

/-!
# Prime reciprocal sums of odd perfect and primitive non-deficient numbers

## Main statements

* `eulerianForm_exponent_eq_one_or_pow_five_lt`: if `(n, q, e, m)` is in Eulerian form then
  `e = 1` or `q ^ 5 < 2 * m ^ 2` (Proposition 11).
* `oddPerfect_abundancySup_le`: an upper bound on `H(n) = ∏_{p ∣ n} p/(p-1)` for an odd perfect
  number `n` in terms of its least prime factor `n.minFac` (Proposition 5).
* `exists_abundancySup_le_two_add_div_minFac`: there is a real constant `C` such that every
  primitive non-deficient number `n` with least prime factor `p₁` satisfies `H(n) ≤ 2 + C/p₁`,
  where `H(n)` is `abundancySup` (Proposition 8).
* `not_abundancySup_oddPart_succ_lt_two_and_two_lt`: there is no odd prime `q` with
  `H(odd(q+1)) < 2` and `H(q * odd(q+1)) > 2`, where `odd` is the largest odd divisor
  (Proposition 10, corrected to odd primes). The proof combines the prime bound
  `le_two_mul_prod_sub_one_sub_one_of_two_lt` with the factorization `q + 1 = 2 ^ a * m`.

## References

* Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd Perfect or Odd
  Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59 (arXiv:2402.14234v5),
  Propositions 5, 8, 10 (corrected to odd primes) and 11. The paper writes
  `H(n) = ∏_{p ∣ n} p/(p-1)` for `abundancySup` and `p₁` for `n.minFac`.
-/

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

namespace MetaMathlibExt

/-- **Fifth-power bound on the Euler prime of an odd perfect number.** If $(n, q, e, m)$ is in
Eulerian form, that is, $n$ is an odd perfect number, $q$ is a prime coprime to $m$,
$n = q^e m^2$ and $q \equiv e \equiv 1 \pmod 4$, then $e = 1$ or $q^5 < 2m^2$, that is,
$q < 2^{1/5} m^{2/5}$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 11 (`integers-2025-A59-prop-11`). -/
public theorem eulerianForm_exponent_eq_one_or_pow_five_lt
    (n q e m : ℕ) (h : EulerianForm n q e m) :
    e = 1 ∨ q ^ 5 < 2 * m ^ 2 := by
  obtain ⟨hperf, _hodd, hq, hnm, _hq4, he4, hcop⟩ := h
  by_cases he1 : e = 1
  · exact Or.inl he1
  · right
    have he5 : 5 ≤ e := by omega
    have hn_pos : 0 < n := hperf.2
    have hm_pos : 0 < m := by
      by_contra hcon
      have hm0 : m = 0 := by omega
      rw [hm0, zero_pow two_ne_zero, mul_zero] at hnm
      omega
    have hcop_pow : (q ^ e).Coprime (m ^ 2) := hcop.pow e 2
    have hsigma_mul : (ArithmeticFunction.sigma 1) (q ^ e * m ^ 2)
        = (ArithmeticFunction.sigma 1) (q ^ e) * (ArithmeticFunction.sigma 1) (m ^ 2) :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pow
    have hsigma_n : (ArithmeticFunction.sigma 1) (q ^ e)
        * (ArithmeticFunction.sigma 1) (m ^ 2) = 2 * (q ^ e * m ^ 2) := by
      rw [← hsigma_mul, ← hnm, ArithmeticFunction.sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
    have hS_sum : (ArithmeticFunction.sigma 1) (q ^ e)
        = ∑ k ∈ Finset.range (e + 1), q ^ k :=
      ArithmeticFunction.sigma_one_apply_prime_pow hq
    have hS_split : (ArithmeticFunction.sigma 1) (q ^ e)
        = 1 + q * (∑ k ∈ Finset.range e, q ^ k) := by
      rw [hS_sum, Finset.sum_range_succ']
      have hpow : ∀ k ∈ Finset.range e, q ^ (k + 1) = q * q ^ k :=
        fun k _ => pow_succ' q k
      rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, pow_zero, add_comm]
    have hS_cop : ((ArithmeticFunction.sigma 1) (q ^ e)).Coprime (q ^ e) := by
      have hq1 : Nat.Coprime q (1 + q * (∑ k ∈ Finset.range e, q ^ k)) :=
        (Nat.coprime_add_mul_left_right q 1 _).mpr (Nat.coprime_one_right q)
      have hSq : ((ArithmeticFunction.sigma 1) (q ^ e)).Coprime q := by
        rw [hS_split]
        exact hq1.symm
      simpa using hSq.pow 1 e
    have hS_dvd : (ArithmeticFunction.sigma 1) (q ^ e) ∣ q ^ e * (2 * m ^ 2) :=
      ⟨(ArithmeticFunction.sigma 1) (m ^ 2), by rw [hsigma_n]; ring⟩
    have hS_dvd2 : (ArithmeticFunction.sigma 1) (q ^ e) ∣ 2 * m ^ 2 :=
      hS_cop.dvd_of_dvd_mul_left hS_dvd
    have hS_le : (ArithmeticFunction.sigma 1) (q ^ e) ≤ 2 * m ^ 2 :=
      Nat.le_of_dvd (by have h2 : 0 < m ^ 2 := pow_pos hm_pos 2; omega) hS_dvd2
    have hSq_lt : q ^ e < (ArithmeticFunction.sigma 1) (q ^ e) := by
      rw [hS_sum, Finset.sum_range_succ]
      have hmem : 0 ∈ Finset.range e := Finset.mem_range.mpr (by omega)
      have h1 : 1 ≤ ∑ k ∈ Finset.range e, q ^ k := by
        have hle := Finset.single_le_sum (s := Finset.range e) (f := fun k => q ^ k)
          (fun i _ => Nat.zero_le _) hmem
        simpa using hle
      omega
    have hq5 : q ^ 5 ≤ q ^ e := Nat.pow_le_pow_right hq.pos he5
    calc q ^ 5 ≤ q ^ e := hq5
      _ < (ArithmeticFunction.sigma 1) (q ^ e) := hSq_lt
      _ ≤ 2 * m ^ 2 := hS_le

private theorem abundancyIndex_eq_two_of_perfect (n : ℕ) (hperf : n.Perfect) :
    abundancyIndex n = 2 := by
  have hpos : 0 < n := hperf.2
  have hsum := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [abundancyIndex, hsum, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_cancel_right₀ 2 hn0

private theorem minFac_ge_three (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) :
    3 ≤ n.minFac := by
  have hpos : 0 < n := hperf.2
  have hn1 : n ≠ 1 := by
    intro h
    have hsum := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
    rw [h] at hsum
    simp at hsum
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  have h2 : n.minFac ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.minFac_dvd n)
  have hle := hp.two_le
  omega

-- x/(x - 1) = 1 + 1/(x - 1) for x > 1
private theorem div_sub_one_eq_one_add {x : ℚ} (hx : 1 < x) :
    x / (x - 1) = 1 + 1 / (x - 1) := by
  rw [one_add_div (sub_pos.mpr hx).ne', sub_add_cancel]

-- 1/(x^k - 1) is nonnegative for x ≥ 1
private theorem one_div_pow_sub_one_nonneg {x : ℚ} (hx : 1 ≤ x) (k : ℕ) :
    0 ≤ 1 / (x ^ k - 1) :=
  one_div_nonneg.mpr (sub_nonneg.mpr (one_le_pow₀ hx))

private theorem one_div_cube_le (k : ℕ) (hk : 3 ≤ k) :
    1 / (k : ℚ) ^ 3 ≤ (1 / ((k : ℚ) - 2) ^ 2 - 1 / (k : ℚ) ^ 2) / 4 := by
  have hkR : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℚ) < k := by linarith
  have hk2 : (0 : ℚ) < (k : ℚ) - 2 := by linarith
  have hk0' : (k : ℚ) ≠ 0 := ne_of_gt hk0
  have hk2' : (k : ℚ) - 2 ≠ 0 := ne_of_gt hk2
  have hk2s' : ((k : ℚ) - 2) ^ 2 ≠ 0 := pow_ne_zero 2 hk2'
  have hks' : (k : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hk0'
  have e : (1 : ℚ) / ((k : ℚ) - 2) ^ 2 - 1 / (k : ℚ) ^ 2 =
      (4 * (k : ℚ) - 4) / (((k : ℚ) - 2) ^ 2 * (k : ℚ) ^ 2) := by
    field_simp
    ring
  have h4 : (4 : ℚ) / (k : ℚ) ^ 3 ≤ 1 / ((k : ℚ) - 2) ^ 2 - 1 / (k : ℚ) ^ 2 := by
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3k : (0 : ℚ) ≤ 4 * (k : ℚ) ^ 2 * (3 * (k : ℚ) - 4) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith [h3k]
  have h4' : (4:ℚ) * (1/(k:ℚ)^3) ≤ 1/((k:ℚ)-2)^2-1/(k:ℚ)^2 := by
    simpa only [mul_one_div] using h4
  linarith [h4']

private theorem sum_inv_cube_le (s : Finset ℕ) (m : ℕ) (hm_odd : Odd m)
    (hs : ∀ p ∈ s, Odd p ∧ m ≤ p) :
    ∑ p ∈ s, (1 : ℚ) / (p : ℚ) ^ 3 ≤ 1 / (m : ℚ) ^ 3 + 1 / (4 * (m : ℚ) ^ 2) := by
  have hm1 : 1 ≤ m := by
    obtain ⟨u, hu⟩ := hm_odd
    omega
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hφ_eq : ∀ p ∈ s, p = m + 2 * ((p - m) / 2) := by
    intro p hp
    obtain ⟨hpo, hmp⟩ := hs p hp
    obtain ⟨u, hu⟩ := hm_odd
    obtain ⟨v, hv⟩ := hpo
    have hev : Even (p - m) := ⟨v - u, by omega⟩
    obtain ⟨w, hw⟩ := hev
    omega
  have hinj : Set.InjOn (fun p => (p - m) / 2) (↑s : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have e1 := hφ_eq p₁ (Finset.mem_coe.mp hp₁)
    have e2 := hφ_eq p₂ (Finset.mem_coe.mp hp₂)
    have heq' : (p₁ - m) / 2 = (p₂ - m) / 2 := heq
    omega
  have hMbound : ∀ p ∈ s, p ≤ ∑ p ∈ s, p := by
    intro p hp
    exact Finset.single_le_sum (f := fun x => x) (fun i _ => Nat.zero_le i) hp
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ s, p ≤ M := ⟨∑ p ∈ s, p, hMbound⟩
  have himg : s.image (fun p => (p - m) / 2) ⊆ Finset.range (M + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨p, hp, heq⟩ := hi
    have heq' : (p - m) / 2 = i := heq
    rw [Finset.mem_range, ← heq']
    have h1 := hM p hp
    have h2 := hφ_eq p hp
    omega
  have hsum_eq : ∑ p ∈ s, (1 : ℚ) / (p : ℚ) ^ 3 =
      ∑ i ∈ s.image (fun p => (p - m) / 2), (1 : ℚ) / ((m + 2 * i : ℕ) : ℚ) ^ 3 := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hp
    have e : (p : ℚ) = ((m + 2 * ((p - m) / 2) : ℕ) : ℚ) := by
      exact_mod_cast hφ_eq p hp
    rw [e]
  rw [hsum_eq]
  have hnn : ∀ i ∈ Finset.range (M + 1), i ∉ s.image (fun p => (p - m) / 2) →
      (0 : ℚ) ≤ 1 / ((m + 2 * i : ℕ) : ℚ) ^ 3 := by
    intro i _ _
    positivity
  have hsub : ∑ i ∈ s.image (fun p => (p - m) / 2), (1:ℚ)/((m+2*i:ℕ):ℚ)^3 ≤
      ∑ i ∈ Finset.range (M + 1), (1:ℚ)/((m+2*i:ℕ):ℚ)^3 :=
    Finset.sum_le_sum_of_subset_of_nonneg himg hnn
  refine hsub.trans ?_
  have hrange : ∑ i ∈ Finset.range (M + 1), (1:ℚ)/((m+2*i:ℕ):ℚ)^3 ≤
      1/(m:ℚ)^3 + 1/(4*(m:ℚ)^2) := by
    simp only [Finset.sum_range_succ']
    simp only [mul_zero, add_zero]
    have hterm : ∀ k ∈ Finset.range M,
        (1:ℚ)/((m+2*(k+1):ℕ):ℚ)^3 ≤
          (1/((m+2*k:ℕ):ℚ)^2-1/((m+2*(k+1):ℕ):ℚ)^2)/4 := by
      intro k _
      have hk3 : 3 ≤ m + 2 * (k + 1) := by omega
      have hF := one_div_cube_le (m + 2 * (k + 1)) hk3
      have hcast : ((m + 2 * (k + 1) : ℕ):ℚ) - 2 = ((m + 2 * k : ℕ):ℚ) := by
        have hnat : m + 2 * (k + 1) = (m + 2 * k) + 2 := by ring
        rw [hnat]
        push_cast
        ring
      rw [hcast] at hF
      exact hF
    have htail : ∑ k ∈ Finset.range M, (1:ℚ)/((m+2*(k+1):ℕ):ℚ)^3 ≤
        1/(4*(m:ℚ)^2) := by
      have hle : ∑ k ∈ Finset.range M, (1:ℚ)/((m+2*(k+1):ℕ):ℚ)^3 ≤
          ∑ k ∈ Finset.range M,
            ((1/((m+2*k:ℕ):ℚ)^2-1/((m+2*(k+1):ℕ):ℚ)^2)/4) :=
        Finset.sum_le_sum hterm
      have hdiv : ∑ k ∈ Finset.range M,
          ((1/((m+2*k:ℕ):ℚ)^2-1/((m+2*(k+1):ℕ):ℚ)^2)/4) =
          (∑ k ∈ Finset.range M,
            (1/((m+2*k:ℕ):ℚ)^2-1/((m+2*(k+1):ℕ):ℚ)^2))/4 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      have htele : ∑ k ∈ Finset.range M,
          (1/((m+2*k:ℕ):ℚ)^2-1/((m+2*(k+1):ℕ):ℚ)^2) =
          1/(m:ℚ)^2 - 1/((m+2*M:ℕ):ℚ)^2 := by
        have h := Finset.sum_range_sub' (fun j : ℕ => (1:ℚ)/((m+2*j:ℕ):ℚ)^2) M
        simpa only [mul_zero, add_zero] using h
      rw [hdiv, htele] at hle
      have hM0 : (0:ℚ) ≤ 1/((m+2*M:ℕ):ℚ)^2 := by positivity
      have h2 : ((1:ℚ)/(m:ℚ)^2)/4 = 1/(4*(m:ℚ)^2) := by
        simp only [div_eq_mul_inv, one_mul, mul_inv]
        ring
      have heq : (1/(m:ℚ)^2-1/((m+2*M:ℕ):ℚ)^2)/4 ≤ 1/(4*(m:ℚ)^2) := by
        linarith [hM0, h2]
      exact hle.trans heq
    linarith [htail]
  exact hrange

private theorem prod_one_add_le (s : Finset ℕ) (x : ℕ → ℚ) :
    (∀ p ∈ s, 0 ≤ x p) → ∑ p ∈ s, x p < 1 →
    ∏ p ∈ s, (1 + x p) ≤ 1 / (1 - ∑ p ∈ s, x p) := by
  induction s using Finset.induction with
  | empty => intro _ _; simp
  | insert a t hat ih =>
    intro hx0 hx1
    have hx0t : ∀ p ∈ t, 0 ≤ x p := fun p hp => hx0 p (Finset.mem_insert_of_mem hp)
    have hxa0 : (0:ℚ) ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have hsumt : ∑ p ∈ t, x p ≤ ∑ p ∈ insert a t, x p := by
      rw [Finset.sum_insert hat]
      linarith
    have hx1t : ∑ p ∈ t, x p < 1 := lt_of_le_of_lt hsumt hx1
    have ih' := ih hx0t hx1t
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    have hSt0 : (0:ℚ) ≤ ∑ p ∈ t, x p := Finset.sum_nonneg hx0t
    have h1 : (0:ℚ) < 1 - ∑ p ∈ t, x p := by linarith
    have h2 : (0:ℚ) < 1 - (x a + ∑ p ∈ t, x p) := by
      have hlt : x a + ∑ p ∈ t, x p < 1 := by
        rwa [Finset.sum_insert hat] at hx1
      linarith
    have hmul : (1 + x a) * ∏ p ∈ t, (1 + x p) ≤
        (1 + x a) * (1 / (1 - ∑ p ∈ t, x p)) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    refine hmul.trans ?_
    rw [le_div_iff₀ h2]
    have hSt1 : (1:ℚ) - ∑ p ∈ t, x p ≠ 0 := ne_of_gt h1
    field_simp
    nlinarith [mul_nonneg hxa0 hSt0, sq_nonneg (x a), hxa0, hSt0]

private theorem combine_le (u S C : ℚ) (hu0 : 0 ≤ u)
    (hy : u + S ≤ C / (1 + C)) (hC0 : 0 < C) (B : ℚ)
    (hB : B ≤ 1 / (1 - S)) :
    (1 + u) * B ≤ 1 + C := by
  have hC1 : (0:ℚ) < 1 + C := by linarith
  have hCC : C / (1 + C) < 1 := by
    rw [div_lt_one hC1]
    linarith
  have hy1 : u + S < 1 := lt_of_le_of_lt hy hCC
  have hS1 : S < 1 := by linarith
  have h1S : (0:ℚ) < 1 - S := by linarith
  have h1u : (0:ℚ) ≤ 1 + u := by linarith
  have hBB : (1 + u) * B ≤ (1 + u) * (1 / (1 - S)) :=
    mul_le_mul_of_nonneg_left hB h1u
  have h1 : (u + S) * (1 + C) ≤ C := by
    have h2 := mul_le_mul_of_nonneg_right hy hC1.le
    rwa [div_mul_cancel₀ _ hC1.ne'] at h2
  refine hBB.trans ?_
  rw [mul_one_div, div_le_iff₀ h1S]
  nlinarith [h1, mul_nonneg hu0 hC0.le]

private theorem one_div_sub_one_le (p : ℕ) (hp : 3 ≤ p) :
    (1 : ℚ) / ((p : ℚ) ^ 3 - 1) ≤ (27 / 26) / (p : ℚ) ^ 3 := by
  have hpR : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  have h27 : (27 : ℚ) ≤ (p : ℚ) ^ 3 := by
    calc (27:ℚ) = (3:ℚ)^3 := by norm_num
      _ ≤ (p:ℚ)^3 := pow_le_pow_left₀ (show (0:ℚ) ≤ 3 by norm_num) hpR 3
  have h1 : (0:ℚ) < (p:ℚ)^3-1 := by linarith
  have h2 : (0:ℚ) < (p:ℚ)^3 := pow_pos hp0 3
  rw [div_le_div_iff₀ h1 h2]
  linarith [h27]

private theorem prod_le_one_add (n j : ℕ) (hodd : Odd n) (hperf : n.Perfect)
    (hjmem : j ∈ n.primeFactors) (h2m : 2 * n.minFac ≤ j + 1) :
    (j : ℚ) ^ 2 / ((j : ℚ) ^ 2 - 1) *
        ∏ p ∈ n.primeFactors.erase j, (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) ≤
      1 + 9 / (8 * (n.minFac : ℚ) ^ 2) := by
  set s : Finset ℕ := n.primeFactors.erase j with hs_def
  have hm3 : 3 ≤ n.minFac := minFac_ge_three n hodd hperf
  have hmR : (3:ℚ) ≤ n.minFac := by exact_mod_cast hm3
  have hm0 : (0:ℚ) < n.minFac := by linarith
  have hm0' : (n.minFac:ℚ) ≠ 0 := ne_of_gt hm0
  have h8pos : (0:ℚ) < 8*(n.minFac:ℚ)^2 := mul_pos (by norm_num) (pow_pos hm0 2)
  have h4pos : (0:ℚ) < 4*(n.minFac:ℚ)*((n.minFac:ℚ)-1) :=
    mul_pos (mul_pos (by norm_num) hm0) (by linarith)
  have hj1 : (1:ℚ) < j := by exact_mod_cast (Nat.prime_of_mem_primeFactors hjmem).one_lt
  have hmodd : Odd n.minFac := hodd.of_dvd_nat (Nat.minFac_dvd n)
  have hs_mem : ∀ p ∈ s, Odd p ∧ n.minFac ≤ p := by
    intro p hp
    rw [hs_def] at hp
    have hpm : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpm
    exact ⟨hodd.of_dvd_nat hpdvd,
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hpm).two_le hpdvd⟩
  have hs1 : ∀ p ∈ s, (1:ℚ) < p := by
    intro p hp
    exact_mod_cast (by omega : 1 < 3).trans_le (hm3.trans (hs_mem p hp).2)
  have hsum3 : ∑ p ∈ s, (1:ℚ)/(p:ℚ)^3 ≤
      1/(n.minFac:ℚ)^3+1/(4*(n.minFac:ℚ)^2) :=
    sum_inv_cube_le s n.minFac hmodd hs_mem
  have hS_le : ∑ p ∈ s, (1:ℚ)/((p:ℚ)^3-1) ≤
      (27/26)*(1/(n.minFac:ℚ)^3+1/(4*(n.minFac:ℚ)^2)) := by
    have hterm : ∀ p ∈ s, (1:ℚ)/((p:ℚ)^3-1) ≤ (27/26)/((p:ℚ)^3) := by
      intro p hp
      have hp3 : 3 ≤ p := le_trans hm3 (hs_mem p hp).2
      exact one_div_sub_one_le p hp3
    have hle : ∑ p ∈ s, (1:ℚ)/((p:ℚ)^3-1) ≤ ∑ p ∈ s, ((27/26:ℚ)/(p:ℚ)^3) :=
      Finset.sum_le_sum hterm
    have hconv : ∑ p ∈ s, ((27/26:ℚ)/(p:ℚ)^3) =
        (27/26)*(∑ p ∈ s, (1:ℚ)/(p:ℚ)^3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_eq_mul_one_div]
    rw [hconv] at hle
    have hle2 := mul_le_mul_of_nonneg_left hsum3 (show (0:ℚ) ≤ 27/26 by norm_num)
    exact hle.trans hle2
  have hu_le : (1:ℚ)/((j:ℚ)^2-1) ≤ 1/(4*(n.minFac:ℚ)*((n.minFac:ℚ)-1)) := by
    have hj_ge : (2*(n.minFac:ℚ)-1) ≤ (j:ℚ) := by
      have hcast : (2:ℚ)*(n.minFac:ℚ) ≤ (j:ℚ)+1 := by exact_mod_cast h2m
      linarith
    have hsq : (4*(n.minFac:ℚ)*((n.minFac:ℚ)-1)) ≤ (j:ℚ)^2-1 := by
      have h2m1 : (0:ℚ) ≤ 2*(n.minFac:ℚ)-1 := by linarith
      have hpow := pow_le_pow_left₀ h2m1 hj_ge 2
      linarith [hpow]
    exact one_div_le_one_div_of_le h4pos hsq
  have hb1 : (1:ℚ)/(4*(n.minFac:ℚ)*((n.minFac:ℚ)-1)) ≤ 3/(8*(n.minFac:ℚ)^2) := by
    rw [div_le_div_iff₀ h4pos h8pos]
    have hprod : (0:ℚ) ≤ (n.minFac:ℚ)*((n.minFac:ℚ)-3) :=
      mul_nonneg hm0.le (by linarith)
    linarith [hprod]
  have hb2a : (1:ℚ)/(n.minFac:ℚ)^3 ≤ 1/(3*(n.minFac:ℚ)^2) := by
    refine one_div_le_one_div_of_le ?_ ?_
    · exact mul_pos (by norm_num) (pow_pos hm0 2)
    · have hprod : (0:ℚ) ≤ (n.minFac:ℚ)^2*((n.minFac:ℚ)-3) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith [hprod]
  have hb2 : (27/26:ℚ)*((1:ℚ)/(n.minFac:ℚ)^3+1/(4*(n.minFac:ℚ)^2)) ≤
      (27/26)*(1/(3*(n.minFac:ℚ)^2)+1/(4*(n.minFac:ℚ)^2)) := by
    apply mul_le_mul_of_nonneg_left _ (show (0:ℚ) ≤ 27/26 by norm_num)
    linarith [hb2a]
  have hb3 : (3:ℚ)/(8*(n.minFac:ℚ)^2) +
      (27/26)*(1/(3*(n.minFac:ℚ)^2)+1/(4*(n.minFac:ℚ)^2)) = 51/(52*(n.minFac:ℚ)^2) := by
    have hC' : (n.minFac:ℚ)^2 ≠ 0 := pow_ne_zero 2 hm0'
    field_simp
    ring
  have hy51 : (1:ℚ)/((j:ℚ)^2-1) + ∑ p ∈ s, (1:ℚ)/((p:ℚ)^3-1) ≤
      51/(52*(n.minFac:ℚ)^2) := by
    calc (1:ℚ)/((j:ℚ)^2-1) + ∑ p ∈ s, (1:ℚ)/((p:ℚ)^3-1)
        ≤ 1/(4*(n.minFac:ℚ)*((n.minFac:ℚ)-1)) +
            (27/26)*(1/(n.minFac:ℚ)^3+1/(4*(n.minFac:ℚ)^2)) :=
          add_le_add hu_le hS_le
      _ ≤ 3/(8*(n.minFac:ℚ)^2) + (27/26)*(1/(3*(n.minFac:ℚ)^2)+1/(4*(n.minFac:ℚ)^2)) :=
          add_le_add hb1 hb2
      _ = 51/(52*(n.minFac:ℚ)^2) := hb3
  have hb4 : (51:ℚ)/(52*(n.minFac:ℚ)^2) ≤ 9/(8*(n.minFac:ℚ)^2+9) := by
    have d1 : (0:ℚ) < 52*(n.minFac:ℚ)^2 := mul_pos (by norm_num) (pow_pos hm0 2)
    have d2 : (0:ℚ) < 8*(n.minFac:ℚ)^2+9 := by linarith
    rw [div_le_div_iff₀ d1 d2]
    have h9 : (9:ℚ) ≤ (n.minFac:ℚ)^2 := by linarith [sq_nonneg ((n.minFac:ℚ)-3)]
    linarith [h9]
  have hCeq : (9:ℚ)/(8*(n.minFac:ℚ)^2+9) =
      (9/(8*(n.minFac:ℚ)^2)) / (1 + 9/(8*(n.minFac:ℚ)^2)) := by
    have h8 : (8:ℚ)*(n.minFac:ℚ)^2 ≠ 0 := h8pos.ne'
    have h89 : (8:ℚ)*(n.minFac:ℚ)^2+9 ≠ 0 := by linarith
    field_simp
  have hy : (1:ℚ)/((j:ℚ)^2-1) + ∑ p ∈ s, (1:ℚ)/((p:ℚ)^3-1) ≤
      (9/(8*(n.minFac:ℚ)^2)) / (1 + 9/(8*(n.minFac:ℚ)^2)) := by
    rw [← hCeq]
    exact hy51.trans hb4
  have hC0 : (0:ℚ) < 9/(8*(n.minFac:ℚ)^2) := div_pos (by norm_num) h8pos
  have hu0 : (0:ℚ) ≤ 1/((j:ℚ)^2-1) := one_div_pow_sub_one_nonneg hj1.le 2
  have hx0 : ∀ p ∈ s, (0:ℚ) ≤ 1/((p:ℚ)^3-1) := fun p hp =>
    one_div_pow_sub_one_nonneg (hs1 p hp).le 3
  have hS1 : ∑ p ∈ s, (1:ℚ)/((p:ℚ)^3-1) < 1 := by
    have hCC : (9/(8*(n.minFac:ℚ)^2)) / (1 + 9/(8*(n.minFac:ℚ)^2)) < 1 := by
      rw [div_lt_one (by linarith : (0:ℚ) < 1 + 9/(8*(n.minFac:ℚ)^2))]
      linarith
    have hlt := lt_of_le_of_lt hy hCC
    linarith
  have hBle : ∏ p ∈ s, (1 + (1:ℚ)/((p:ℚ)^3-1)) ≤
      1/(1-∑ p ∈ s, (1:ℚ)/((p:ℚ)^3-1)) :=
    prod_one_add_le s _ hx0 hS1
  have hBeq : ∏ p ∈ s, (p:ℚ)^3/((p:ℚ)^3-1) =
      ∏ p ∈ s, (1 + (1:ℚ)/((p:ℚ)^3-1)) :=
    Finset.prod_congr rfl fun p hp =>
      div_sub_one_eq_one_add (one_lt_pow₀ (hs1 p hp) three_ne_zero)
  rw [div_sub_one_eq_one_add (one_lt_pow₀ hj1 two_ne_zero), hBeq]
  exact combine_le (1/((j:ℚ)^2-1)) (∑ p ∈ s, 1/((p:ℚ)^3-1)) (9/(8*(n.minFac:ℚ)^2))
    hu0 hy hC0 _ hBle

/-- **Bound on the prime product of an odd perfect number via its least prime factor.** Let $n$ be
an odd perfect number with least prime factor $p_1$, and let $H(n) = \prod_{p \mid n} p/(p-1)$,
the product over the primes $p$ dividing $n$. Then $H(n) \le 2 + \frac{9}{4 p_1^2}$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 5 (`integers-2025-A59-prop-5`). -/
public theorem oddPerfect_abundancySup_le
    (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) :
    abundancySup n ≤ 2 + 9 / (4 * (n.minFac : ℚ) ^ 2) := by
  obtain ⟨j, hjmem, -, hj4, heven, h2m⟩ := euler_odd_perfect_factorization n hodd hperf
  have hjodd : Odd (n.factorization j) := Nat.odd_iff.2 (by omega)
  have hdiv := abundancySup_div_abundancyIndex_le_of_single_odd_exponent n j hodd
    hjmem hjodd heven
  have hindex := abundancyIndex_eq_two_of_perfect n hperf
  rw [hindex] at hdiv
  have hpos : (0 : ℚ) < 2 := by norm_num
  have hle : abundancySup n ≤
      ((j : ℚ) ^ 2 / ((j : ℚ) ^ 2 - 1) *
        ∏ p ∈ n.primeFactors.erase j, (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) * 2 :=
    (div_le_iff₀ hpos).mp hdiv
  have hanalytic := prod_le_one_add n j hodd hperf hjmem h2m
  have hminpos : (0 : ℚ) < n.minFac := by exact_mod_cast Nat.minFac_pos n
  have h2nn : (0 : ℚ) ≤ 2 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hanalytic h2nn
  have heq : (1 + 9 / (8 * (n.minFac : ℚ) ^ 2)) * 2 =
      2 + 9 / (4 * (n.minFac : ℚ) ^ 2) := by
    have hx0 : (n.minFac : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hminpos)
    field_simp
    ring
  calc abundancySup n ≤
        ((j : ℚ) ^ 2 / ((j : ℚ) ^ 2 - 1) *
          ∏ p ∈ n.primeFactors.erase j, (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) * 2 :=
        hle
      _ ≤ (1 + 9 / (8 * (n.minFac : ℚ) ^ 2)) * 2 := hmul
      _ = 2 + 9 / (4 * (n.minFac : ℚ) ^ 2) := heq

-- Preliminary: primitive non-deficient implies n ≥ 2
private theorem two_le_of_prim (n : ℕ) (hn : IsPrimitiveNondeficient n) : 2 ≤ n := by
  obtain ⟨⟨hn0, hsum⟩, _⟩ := hn
  by_contra h
  have hlt : n < 2 := lt_of_not_ge h
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl
  · exact absurd rfl hn0
  · have h1 : ∑ d ∈ Nat.divisors 1, d = 1 := by decide
    omega

private theorem minFac_ge_two (n : ℕ) (hn2 : 2 ≤ n) : 2 ≤ n.minFac := by
  have hn1 : n ≠ 1 := by omega
  exact (Nat.minFac_prime hn1).two_le

private theorem factor_pos (n p : ℕ) (hn0 : n ≠ 0) (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  have h := Nat.mem_primeFactors.mp hp
  exact Nat.Prime.factorization_pos_of_dvd h.1 hn0 h.2.1

-- abundancyIndex of proper deficient divisor is < 2
private theorem abund_lt_two_of_def (m : ℕ) (hm0 : m ≠ 0)
    (hdef : ∑ d ∈ Nat.divisors m, d < 2 * m) : abundancyIndex m < 2 := by
  have hmR : (0 : ℚ) < (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  rw [abundancyIndex, div_lt_iff₀ hmR]
  have hcast : ((∑ d ∈ Nat.divisors m, d : ℕ) : ℚ) < ((2 * m : ℕ) : ℚ) := by
    exact_mod_cast hdef
  push_cast at hcast ⊢
  linarith

-- Main h bound: h(n) < 2 + 2/p1
private theorem abund_lt (n : ℕ) (hn : IsPrimitiveNondeficient n) :
    abundancyIndex n < 2 + 2 / (n.minFac : ℚ) := by
  have hn2 : 2 ≤ n := two_le_of_prim n hn
  have hn0 : n ≠ 0 := hn.1.1
  have hn_pos : 0 < n := by omega
  have hp1_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have ha1 : 1 ≤ n.factorization n.minFac := hp1_prime.factorization_pos_of_dvd hn0 hpdvd
  have hdiv_pos : 0 < n / n.minFac := Nat.div_pos (Nat.minFac_le hn_pos) hp1_prime.pos
  have hdef := hn.2 _ (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hpdvd, hn0⟩)
    (Nat.div_lt_self hn_pos hp1_prime.one_lt)
  have h_small : abundancyIndex (n / n.minFac) < 2 :=
    abund_lt_two_of_def _ hdiv_pos.ne' hdef
  have h_big_pos : 0 < abundancyIndex (n / n.minFac) :=
    zero_lt_one.trans_le (Nat.one_le_abundancyIndex hdiv_pos)
  have hp1Q_pos : (0 : ℚ) < (n.minFac : ℚ) := Nat.cast_pos.mpr n.minFac_pos
  have hpow_ge : (n.minFac : ℚ) ≤ (n.minFac : ℚ) ^ n.factorization n.minFac := by
    exact_mod_cast Nat.le_self_pow (by omega) n.minFac
  have h_ratio_le : abundancyIndex n / abundancyIndex (n / n.minFac) ≤
      1 + 1 / (n.minFac : ℚ) := by
    have h1 := abundancyIndex_div_le n n.minFac _ hn_pos hp1_prime ha1 rfl
    have h2 := one_div_le_one_div_of_le hp1Q_pos hpow_ge
    linarith
  -- h(n) = (h(n)/h(n/p)) * h(n/p)
  calc abundancyIndex n = (abundancyIndex n / abundancyIndex (n / n.minFac)) *
        abundancyIndex (n / n.minFac) := (div_mul_cancel₀ _ h_big_pos.ne').symm
    _ < (1 + 1 / (n.minFac : ℚ)) * 2 :=
        mul_lt_mul' h_ratio_le h_small h_big_pos.le (by positivity)
    _ = 2 + 2 / (n.minFac : ℚ) := by ring

-- h < 3 corollary
private theorem abund_lt_three (n : ℕ) (hn : IsPrimitiveNondeficient n) :
    abundancyIndex n < 3 := by
  have hn2 : 2 ≤ n := two_le_of_prim n hn
  have hp1_ge2 : 2 ≤ n.minFac := minFac_ge_two n hn2
  have hp1Q_pos : (0 : ℚ) < (n.minFac : ℚ) := Nat.cast_pos.mpr n.minFac_pos
  have hp1Q_ge : (2 : ℚ) ≤ (n.minFac : ℚ) := by exact_mod_cast hp1_ge2
  have h1 : (2 : ℚ) / (n.minFac : ℚ) ≤ 1 := by
    rw [div_le_one hp1Q_pos]
    linarith
  have h2 := abund_lt n hn
  linarith

-- 1 + sum ≤ prod (1 + .) for nonnegative f
private theorem one_add_sum_le_prod (s : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ s, 0 ≤ f p) : 1 + ∑ p ∈ s, f p ≤ ∏ p ∈ s, (1 + f p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat IH =>
    have hf_a : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ p ∈ t, 0 ≤ f p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hIH := IH hf_t
    have hprod_ge_one : (1 : ℚ) ≤ ∏ p ∈ t, (1 + f p) := by
      apply Finset.one_le_prod₀
      intro p hp
      linarith [hf_t p hp]
    have hfa_le : f a ≤ (∏ p ∈ t, (1 + f p)) * f a := by
      have : (1 : ℚ) * f a ≤ (∏ p ∈ t, (1 + f p)) * f a :=
        mul_le_mul_of_nonneg_right hprod_ge_one hf_a
      simpa using this
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have h_add := add_le_add hIH hfa_le
    have h_eq1 : (1 + ∑ p ∈ t, f p) + f a = 1 + (f a + ∑ p ∈ t, f p) := by ring
    have h_eq2 : (∏ p ∈ t, (1 + f p)) + (∏ p ∈ t, (1 + f p)) * f a =
        (1 + f a) * (∏ p ∈ t, (1 + f p)) := by ring
    rw [h_eq1, h_eq2] at h_add
    exact h_add

-- h as a product over prime factors
private theorem abund_eq_prod (n : ℕ) (hn : n ≠ 0) :
    abundancyIndex n = ∏ p ∈ n.primeFactors,
      (((∑ k ∈ Finset.range (n.factorization p + 1), p ^ k : ℕ)) : ℚ) /
        (p : ℚ) ^ n.factorization p := by
  have hprod : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  rw [abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, hprod]
  simp only [mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]

-- Each factor is at least 1 + 1/p
private theorem factor_ge_one_add (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    (1 : ℚ) + 1 / (p : ℚ) ≤
      (((∑ k ∈ Finset.range (a + 1), p ^ k : ℕ)) : ℚ) / (p : ℚ) ^ a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  simp only [Nat.add_comm 1 b] at ha ⊢
  -- a = b + 1, so range (b+2) contains b and b+1
  have hpQ_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ (b + 1) := pow_pos hpQ_pos _
  have hpow_ne : (p : ℚ) ^ (b + 1) ≠ 0 := ne_of_gt hpow_pos
  have hpb_ne : (p : ℚ) ^ b ≠ 0 := pow_ne_zero _ (ne_of_gt hpQ_pos)
  -- sum in ℕ is at least p^(b+1) + p^b
  have hsum_ge : p ^ (b + 1) + p ^ b ≤ ∑ k ∈ Finset.range (b + 1 + 1), p ^ k := by
    have hsub : ({b, b + 1} : Finset ℕ) ⊆ Finset.range (b + 1 + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => Nat.zero_le (p ^ i))
    have hsum_pair : ∑ k ∈ ({b, b + 1} : Finset ℕ), p ^ k = p ^ b + p ^ (b + 1) := by
      rw [Finset.sum_pair (by omega)]
    rw [hsum_pair] at hle
    linarith [hle]
  have hcast : ((p ^ (b + 1) + p ^ b : ℕ) : ℚ) ≤
      ((∑ k ∈ Finset.range (b + 1 + 1), p ^ k : ℕ) : ℚ) := by
    exact_mod_cast hsum_ge
  push_cast at hcast ⊢
  rw [le_div_iff₀ hpow_pos]
  -- goal: (1 + 1/p) * p^(b+1) ≤ sum; have p^(b+1) + p^b ≤ sum
  have h_alg : (1 + 1 / (p : ℚ)) * (p : ℚ) ^ (b + 1) =
      (p : ℚ) ^ (b + 1) + (p : ℚ) ^ b := by
    field_simp
    rw [pow_succ]
    ring
  rw [h_alg]
  exact hcast

-- Product of (1+1/p) is at most h(n)
private theorem prod_le_abund (n : ℕ) (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)) ≤ abundancyIndex n := by
  rw [abund_eq_prod n hn0]
  apply Finset.prod_le_prod₀ _ _
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpQ_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hprime.pos
    positivity
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have ha : 1 ≤ n.factorization p := factor_pos n p hn0 hp
    exact factor_ge_one_add p _ hprime ha

-- T(n) = sum 1/p is less than 2
private theorem sum_inv_lt_two (n : ℕ) (hn : IsPrimitiveNondeficient n) :
    ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) < 2 := by
  have h3 : abundancyIndex n < 3 := abund_lt_three n hn
  have hn0 : n ≠ 0 := hn.1.1
  have h1 : (1 : ℚ) + ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) ≤
      ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)) := by
    apply one_add_sum_le_prod
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpQ_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hprime.pos
    positivity
  have h2 : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)) ≤ abundancyIndex n :=
    prod_le_abund n hn0
  linarith

-- p^(a+1) ≥ 4 for prime p and a ≥ 1
private theorem pow_succ_ge_four (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    4 ≤ p ^ (a + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : p ^ 2 ≤ p ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
  norm_num at h2 ⊢
  linarith [h1, h2]

-- y_p ≤ 2 / p^(a+1)
private theorem y_le_two_div_pow (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    (1 : ℚ) / ((p : ℚ) ^ (a + 1) - 1) ≤ 2 / (p : ℚ) ^ (a + 1) := by
  have hpQ : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hX : (2 : ℚ) ≤ (p : ℚ) ^ (a + 1) := by
    have h4 : (4 : ℚ) ≤ (p : ℚ) ^ (a + 1) := by
      have h4n : 4 ≤ p ^ (a + 1) := pow_succ_ge_four p a hp ha
      have hcast : ((4 : ℕ) : ℚ) ≤ ((p ^ (a + 1) : ℕ) : ℚ) := by exact_mod_cast h4n
      push_cast at hcast ⊢
      linarith [hcast]
    linarith
  have hpos : (0 : ℚ) < (p : ℚ) ^ (a + 1) - 1 := by linarith
  have hposX : (0 : ℚ) < (p : ℚ) ^ (a + 1) := by linarith
  rw [div_le_div_iff₀ hpos hposX]
  nlinarith [hX]

-- p^(a+1) ≥ p^2
private theorem pow_succ_ge_sq (p a : ℕ) (hp : 1 ≤ p) (ha : 1 ≤ a) :
    (p : ℚ) ^ 2 ≤ (p : ℚ) ^ (a + 1) := by
  apply pow_le_pow_right₀ (by exact_mod_cast hp) (by omega)

-- 2/p^(a+1) ≤ 2/p^2
private theorem two_div_pow_le (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    (2 : ℚ) / (p : ℚ) ^ (a + 1) ≤ 2 / (p : ℚ) ^ 2 := by
  have hpQ : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have hle : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ (a + 1) := pow_succ_ge_sq p a hp.one_le ha
  have hpos2 : (0 : ℚ) < (p : ℚ) ^ 2 := by positivity
  apply div_le_div_of_nonneg_left (by norm_num) hpos2 hle

-- 1/p^2 ≤ (1/p1)*(1/p) for p ≥ p1
private theorem inv_sq_le (p p1 : ℕ) (hp : p.Prime) (hle : p1 ≤ p) (hp1 : 2 ≤ p1) :
    (1 : ℚ) / (p : ℚ) ^ 2 ≤ (1 / (p1 : ℚ)) * (1 / (p : ℚ)) := by
  have hpQ_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp1Q_pos : (0 : ℚ) < (p1 : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hleQ : (p1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hle
  have h_inv_le : (1 : ℚ) / (p : ℚ) ≤ 1 / (p1 : ℚ) :=
    one_div_le_one_div_of_le hp1Q_pos hleQ
  have h_nonneg : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  have h_eq : (1 : ℚ) / (p : ℚ) ^ 2 = (1 / (p : ℚ)) * (1 / (p : ℚ)) := by
    rw [div_mul_div_comm]
    simp [pow_two]
  rw [h_eq]
  exact mul_le_mul_of_nonneg_right h_inv_le h_nonneg

-- Sum of 1/p^2 is at most T/p1
private theorem sum_inv_sq_le (n : ℕ) (hn2 : 2 ≤ n) :
    ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) ^ 2 ≤
      (1 / (n.minFac : ℚ)) * ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  exact inv_sq_le p n.minFac hprime
    (Nat.minFac_le_of_dvd hprime.two_le (Nat.dvd_of_mem_primeFactors hp)) (minFac_ge_two n hn2)

-- Sum of y is less than 4/p1
private theorem sum_y_lt (n : ℕ) (hn : IsPrimitiveNondeficient n) :
    ∑ p ∈ n.primeFactors, (1 : ℚ) / ((p : ℚ) ^ (n.factorization p + 1) - 1) <
      4 / (n.minFac : ℚ) := by
  have hn2 : 2 ≤ n := two_le_of_prim n hn
  have hT := sum_inv_lt_two n hn
  have hsq := sum_inv_sq_le n hn2
  have hp1Q_pos : (0 : ℚ) < (n.minFac : ℚ) := Nat.cast_pos.mpr n.minFac_pos
  -- Each y ≤ 2/p^2
  have h_each : ∀ p ∈ n.primeFactors,
      (1 : ℚ) / ((p : ℚ) ^ (n.factorization p + 1) - 1) ≤ 2 / (p : ℚ) ^ 2 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have ha : 1 ≤ n.factorization p := factor_pos n p hn.1.1 hp
    exact (y_le_two_div_pow p _ hprime ha).trans (two_div_pow_le p _ hprime ha)
  have h_sum_le : ∑ p ∈ n.primeFactors, (1 : ℚ) / ((p : ℚ) ^ (n.factorization p + 1) - 1) ≤
      ∑ p ∈ n.primeFactors, (2 : ℚ) / (p : ℚ) ^ 2 :=
    Finset.sum_le_sum h_each
  have h_sum_eq : ∑ p ∈ n.primeFactors, (2 : ℚ) / (p : ℚ) ^ 2 =
      2 * ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h_sum_eq] at h_sum_le
  have h_bound : (2 : ℚ) * ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) ^ 2 <
      4 / (n.minFac : ℚ) := by
    have h1 := mul_lt_mul_of_pos_left hT (one_div_pos.mpr hp1Q_pos)
    have h_eq : (2 : ℚ) * ((1 / (n.minFac : ℚ)) * 2) = 4 / (n.minFac : ℚ) := by ring
    linarith
  exact lt_of_le_of_lt h_sum_le h_bound

-- Product bound for small sums: if sum ≤ 1/2 then prod (1+y) ≤ 1 + 2*sum
private theorem prod_le_one_add_two_mul (s : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ s, 0 ≤ f p) (hsum : ∑ p ∈ s, f p ≤ 1 / 2) :
    ∏ p ∈ s, (1 + f p) ≤ 1 + 2 * ∑ p ∈ s, f p := by
  have hS0 : 0 ≤ ∑ p ∈ s, f p := Finset.sum_nonneg hf
  refine (prod_one_add_le s f hf (by linarith)).trans ?_
  -- 1/(1-S) ≤ 1 + 2S since (1 + 2S)(1 - S) = 1 + S(1 - 2S) ≥ 1
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < 1 - ∑ p ∈ s, f p)]
  nlinarith [mul_nonneg hS0 (by linarith : (0 : ℚ) ≤ 1 - 2 * ∑ p ∈ s, f p)]

-- H/h = prod (1 + y)
private theorem ratio_eq_prod_one_add (n : ℕ) (hn0 : n ≠ 0) :
    abundancySup n / abundancyIndex n =
      ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ (n.factorization p + 1) - 1)) := by
  rw [abund_eq_prod n hn0, abundancySup, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [← div_sub_one_eq_one_add (one_lt_pow₀ hp1 (Nat.succ_ne_zero _))]
  push_cast
  rw [div_div_div_eq, mul_geom_sum, ← pow_succ']

-- Each y_p = 1/(p^(a+1) - 1) is nonnegative
private theorem ratio_term_nonneg (n : ℕ) : ∀ p ∈ n.primeFactors,
    0 ≤ (1 : ℚ) / ((p : ℚ) ^ (n.factorization p + 1) - 1) := fun _ hp =>
  one_div_pow_sub_one_nonneg (by exact_mod_cast Nat.pos_of_mem_primeFactors hp) _

-- H = h * (H/h), so upper bounds for h and H/h multiply
private theorem abundancySup_lt_mul (n : ℕ) (hn0 : n ≠ 0) {a b : ℚ}
    (ha : abundancyIndex n < a) (hb : abundancySup n / abundancyIndex n < b) :
    abundancySup n < a * b := by
  have hpos : 0 < abundancyIndex n :=
    zero_lt_one.trans_le (Nat.one_le_abundancyIndex (Nat.pos_of_ne_zero hn0))
  have hratio : 0 ≤ abundancySup n / abundancyIndex n := by
    rw [ratio_eq_prod_one_add n hn0]
    exact Finset.prod_nonneg fun p hp => add_nonneg zero_le_one (ratio_term_nonneg n p hp)
  calc abundancySup n = abundancyIndex n * (abundancySup n / abundancyIndex n) := by
        field_simp
    _ < a * b := mul_lt_mul'' ha hb hpos.le hratio

-- Large p1 case: H < 2 + 34/p1 in ℚ
private theorem abund_sup_lt_large (n : ℕ) (hn : IsPrimitiveNondeficient n)
    (h8 : 8 ≤ n.minFac) : abundancySup n < 2 + 34 / (n.minFac : ℚ) := by
  have hn0 : n ≠ 0 := hn.1.1
  have hp1Q_ge8 : (8 : ℚ) ≤ (n.minFac : ℚ) := by exact_mod_cast h8
  have hp1Q_pos : (0 : ℚ) < (n.minFac : ℚ) := by linarith
  -- sum y < 4/p1 ≤ 1/2
  have h_sum_lt := sum_y_lt n hn
  have h4_le : (4 : ℚ) / (n.minFac : ℚ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp1Q_pos (by norm_num)]
    linarith
  -- H/h < 1 + 8/p1
  have h_ratio_lt : abundancySup n / abundancyIndex n < 1 + 8 / (n.minFac : ℚ) := by
    rw [ratio_eq_prod_one_add n hn0]
    refine (prod_le_one_add_two_mul _ _ (ratio_term_nonneg n)
      (h_sum_lt.trans_le h4_le).le).trans_lt ?_
    have h_eq : (2 : ℚ) * (4 / (n.minFac : ℚ)) = 8 / (n.minFac : ℚ) := by ring
    linarith
  -- H = h*(H/h) < (2+2/p1)*(1+8/p1) ≤ 2+34/p1
  refine (abundancySup_lt_mul n hn0 (abund_lt n hn) h_ratio_lt).trans_le ?_
  field_simp
  nlinarith

-- prod (1 + f) ≤ exp (sum f) for nonnegative rational f
private theorem prod_one_add_le_exp_sum (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ p ∈ s, 0 ≤ f p) :
    ((∏ p ∈ s, (1 + f p) : ℚ) : ℝ) ≤ Real.exp ((∑ p ∈ s, f p : ℚ) : ℝ) := by
  rw [Rat.cast_prod, Rat.cast_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p _ => ?_
  · exact_mod_cast add_nonneg zero_le_one (hf p hp)
  · push_cast
    linarith [Real.add_one_le_exp (f p : ℝ)]

-- Uniform bound: (H:ℝ) < 27 for all primitive n
private theorem abund_sup_lt_unif (n : ℕ) (hn : IsPrimitiveNondeficient n) :
    (abundancySup n : ℝ) < 27 := by
  have hn0 : n ≠ 0 := hn.1.1
  have hp1Q_ge2 : (2 : ℚ) ≤ (n.minFac : ℚ) := by
    exact_mod_cast minFac_ge_two n (two_le_of_prim n hn)
  have h4_le2 : (4 : ℚ) / (n.minFac : ℚ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h_sum_lt2 : ((∑ p ∈ n.primeFactors,
      (1 : ℚ) / ((p : ℚ) ^ (n.factorization p + 1) - 1) : ℚ) : ℝ) < 2 := by
    exact_mod_cast (sum_y_lt n hn).trans_le h4_le2
  have h_exp2_lt9 : Real.exp (2 : ℝ) < 9 := by
    have h_eq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, one_add_one_eq_two]
    rw [h_eq]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have h_ratio_lt9 : abundancySup n / abundancyIndex n < 9 := by
    have h := (prod_one_add_le_exp_sum _ _ (ratio_term_nonneg n)).trans_lt
      ((Real.exp_lt_exp.mpr h_sum_lt2).trans h_exp2_lt9)
    rw [ratio_eq_prod_one_add n hn0]
    exact_mod_cast h
  have h := abundancySup_lt_mul n hn0 (abund_lt_three n hn) h_ratio_lt9
  norm_num at h
  exact_mod_cast h

/-- **Bound on $H(n)$ for primitive non-deficient numbers by the least prime factor.** For a
positive integer $n$ write $H(n) = \prod_{p \mid n} p/(p-1)$, the product over the prime
divisors of $n$. There is a real constant $C$ such that every primitive non-deficient number
$n$ with least prime factor $p_1$ satisfies $H(n) \le 2 + C/p_1$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 8 (`integers-2025-A59-prop-8`). -/
public theorem exists_abundancySup_le_two_add_div_minFac :
    ∃ C : ℝ, ∀ n : ℕ, IsPrimitiveNondeficient n →
      (abundancySup n : ℝ) ≤ 2 + C / n.minFac := by
  use 200
  intro n hn
  by_cases h8 : 8 ≤ n.minFac
  · -- Large case: H < 2+34/p1 in ℚ, so ≤ 2+200/p1 in ℝ
    have hQ : abundancySup n < 2 + 34 / (n.minFac : ℚ) := abund_sup_lt_large n hn h8
    have hp1Q_pos : (0 : ℚ) < (n.minFac : ℚ) := Nat.cast_pos.mpr n.minFac_pos
    have h_le_Q : (2 : ℚ) + 34 / (n.minFac : ℚ) ≤ 2 + 200 / (n.minFac : ℚ) := by
      have h1 : (34 : ℚ) / (n.minFac : ℚ) ≤ 200 / (n.minFac : ℚ) := by
        have hpos := hp1Q_pos
        field_simp
        norm_num
      linarith
    have h_lt_Q : abundancySup n < 2 + 200 / (n.minFac : ℚ) := lt_of_lt_of_le hQ h_le_Q
    have h_cast_lt : ((abundancySup n : ℚ) : ℝ) < ((2 + 200 / (n.minFac : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast h_lt_Q
    have h_cast_eq : ((2 + 200 / (n.minFac : ℚ) : ℚ) : ℝ) = 2 + 200 / (n.minFac : ℝ) := by
      push_cast
      ring
    rw [h_cast_eq] at h_cast_lt
    exact le_of_lt h_cast_lt
  · -- Small case: H < 27 ≤ 2+200/p1
    have h8lt : n.minFac < 8 := by omega
    have h_unif : (abundancySup n : ℝ) < 27 := abund_sup_lt_unif n hn
    have hmin_le7 : n.minFac ≤ 7 := by omega
    have hR_pos : (0 : ℝ) < (n.minFac : ℝ) := Nat.cast_pos.mpr n.minFac_pos
    have hR_le7 : (n.minFac : ℝ) ≤ 7 := by exact_mod_cast hmin_le7
    have h25 : (25 : ℝ) ≤ 200 / (n.minFac : ℝ) := by
      rw [le_div_iff₀ hR_pos]
      nlinarith [hR_le7]
    have h27 : (27 : ℝ) ≤ 2 + 200 / (n.minFac : ℝ) := by linarith
    exact le_of_lt (lt_of_lt_of_le h_unif h27)

section OddPart

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

private theorem prod_sub_one_lt_prod_of_nonempty (s : Finset ℕ) :
    (∀ p ∈ s, 2 ≤ p) → s.Nonempty → ∏ p ∈ s, (p - 1) < ∏ p ∈ s, p := fun h2 hne =>
  Finset.prod_lt_prod_of_nonempty₀ (fun p hp => by have := h2 p hp; omega)
    (fun p hp => by have := h2 p hp; omega) hne

private theorem prod_primeFactors_le_self (m : ℕ) (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private theorem prime_not_dvd_ordCompl_succ_self (q : ℕ) (hq : q.Prime) :
    ¬ q ∣ ordCompl[2] (q + 1) := by
  intro hdvd
  have h1 : q ∣ q + 1 := hdvd.trans (Nat.ordCompl_dvd (q + 1) 2)
  have h2 : q ∣ 1 := by
    have hsub := Nat.dvd_sub h1 (dvd_refl q)
    simpa using hsub
  exact hq.ne_one (Nat.dvd_one.mp h2)

/-- **No odd prime $q$ lifts $H$ of the odd part of $q + 1$ across $2$.** For a positive integer
$m$ write $H(m) = \prod_{p \mid m} p/(p-1)$, the product over the prime divisors of $m$, and
$\operatorname{odd}(m)$ for the largest odd divisor of $m$. There is no odd prime $q$ with
$H(\operatorname{odd}(q+1)) < 2$ and $H(q \cdot \operatorname{odd}(q+1)) > 2$.

For $q = 2$ the conclusion fails: $H(3) = 3/2 < 2$ and $H(6) = 3 > 2$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 10, corrected to odd primes (`integers-2025-A59-prop-10`). -/
public theorem not_abundancySup_oddPart_succ_lt_two_and_two_lt
    (q : ℕ) (hq : q.Prime) (hodd : Odd q) :
    ¬ (abundancySup (ordCompl[2] (q + 1)) < 2 ∧
      2 < abundancySup (q * ordCompl[2] (q + 1))) := by
  rintro ⟨hlt, hgt⟩
  have hq1_ne : q + 1 ≠ 0 := by omega
  have hm_pos : 0 < ordCompl[2] (q + 1) := Nat.ordCompl_pos 2 hq1_ne
  have hm_ne : ordCompl[2] (q + 1) ≠ 0 := hm_pos.ne'
  have hqdvd : ¬ q ∣ ordCompl[2] (q + 1) := prime_not_dvd_ordCompl_succ_self q hq
  have h2dvd : ¬ 2 ∣ ordCompl[2] (q + 1) := Nat.not_dvd_ordCompl Nat.prime_two hq1_ne
  have hodd_s : ∀ p ∈ (ordCompl[2] (q + 1)).primeFactors, p.Prime ∧ Odd p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, hpp.odd_of_ne_two ?_⟩
    rintro rfl
    exact h2dvd (Nat.dvd_of_mem_primeFactors hp)
  have hqmem : q ∉ (ordCompl[2] (q + 1)).primeFactors := by
    intro hmem
    exact hqdvd (Nat.mem_primeFactors.mp hmem).2.1
  have hqs : (q * ordCompl[2] (q + 1)).primeFactors =
      insert q (ordCompl[2] (q + 1)).primeFactors := by
    rw [Nat.primeFactors_mul hq.ne_zero hm_ne, hq.primeFactors,
      Finset.singleton_union]
  have hH : abundancySup (q * ordCompl[2] (q + 1)) =
      abundancySup (ordCompl[2] (q + 1)) * ((q : ℚ) / ((q : ℚ) - 1)) := by
    change (∏ p ∈ (q * ordCompl[2] (q + 1)).primeFactors, (p : ℚ) / ((p : ℚ) - 1)) =
      (∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p : ℚ) / ((p : ℚ) - 1)) *
        ((q : ℚ) / ((q : ℚ) - 1))
    rw [hqs, Finset.prod_insert hqmem, mul_comm]
  have hle2 :
      (∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 :=
    hlt.le
  have hgt2 : 2 <
      (∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p : ℚ) / ((p : ℚ) - 1)) *
        ((q : ℚ) / ((q : ℚ) - 1)) := by
    change 2 < abundancySup (ordCompl[2] (q + 1)) * ((q : ℚ) / ((q : ℚ) - 1))
    rw [← hH]
    exact hgt
  have hbound := le_two_mul_prod_sub_one_sub_one_of_two_lt
    _ hodd_s hle2 q hq hodd hgt2
  have hP1 : 1 ≤ ∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p - 1) := by
    have hpos : 0 < ∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p - 1) :=
      Finset.prod_pos (fun p hp =>
        Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
    omega
  have hq1 : q + 1 ≤ 2 * ∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p - 1) := by
    omega
  have hfac : ordCompl[2] (q + 1) * 2 ^ (q + 1).factorization 2 = q + 1 :=
    (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2)
  have h2ddvd : 2 ∣ q + 1 := even_iff_two_dvd.mp hodd.add_one
  have ha : 1 ≤ (q + 1).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hq1_ne h2ddvd
  obtain ⟨b, hb⟩ : ∃ b, (q + 1).factorization 2 = b + 1 :=
    ⟨_, (Nat.sub_add_cancel ha).symm⟩
  have hle : ordCompl[2] (q + 1) * (2 ^ b * 2) ≤
      2 * ∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p - 1) := by
    have h2a : 2 ^ (q + 1).factorization 2 = 2 ^ b * 2 := by
      rw [hb, pow_succ]
    rw [← h2a, hfac]
    exact hq1
  have hstep : ordCompl[2] (q + 1) * 2 ^ b ≤
      ∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p - 1) := by
    have h'' : 2 * (ordCompl[2] (q + 1) * 2 ^ b) ≤
        2 * ∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p - 1) := by
      have heq : 2 * (ordCompl[2] (q + 1) * 2 ^ b) =
          ordCompl[2] (q + 1) * (2 ^ b * 2) := by ac_rfl
      rw [heq]
      exact hle
    exact le_of_mul_le_mul_left h'' (by omega)
  have hm1le : ordCompl[2] (q + 1) ≤ ordCompl[2] (q + 1) * 2 ^ b :=
    calc ordCompl[2] (q + 1) = ordCompl[2] (q + 1) * 1 := (mul_one _).symm
      _ ≤ ordCompl[2] (q + 1) * 2 ^ b :=
        Nat.mul_le_mul_left _ (one_le_pow₀ (by omega : (1 : ℕ) ≤ 2))
  by_cases hm1 : ordCompl[2] (q + 1) = 1
  · have hP : ∏ p ∈ (ordCompl[2] (q + 1)).primeFactors, (p - 1) = 1 := by
      rw [hm1, Nat.primeFactors_one, Finset.prod_empty]
    have hq2 := hq.two_le
    omega
  · have hsne : (ordCompl[2] (q + 1)).primeFactors.Nonempty := by
      obtain ⟨p, hpp, hdvd⟩ := Nat.exists_prime_and_dvd hm1
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hdvd, hm_ne⟩⟩
    have hstrict := prod_sub_one_lt_prod_of_nonempty _
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le) hsne
    have hrad := prod_primeFactors_le_self _ hm_ne
    have hcontra : ordCompl[2] (q + 1) < ordCompl[2] (q + 1) :=
      lt_of_le_of_lt (hm1le.trans hstep) (lt_of_lt_of_le hstrict hrad)
    exact absurd hcontra (lt_irrefl _)

end OddPart

end MetaMathlibExt
