/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage

/-!
# Multiplying period-set members by numbers with no new prime factors

This module proves that multiplying a member `n` of the Lucas period set `S(U)` by a
positive integer `m` whose prime divisors all divide `n` stays in `S(U)`, and that the
product lies in the average set `S'(U)` with integral averages when `n` is coprime to
`P - Q - 1` (if nonzero) or to `Q - 1` (if `P - Q - 1 = 0`). A period-set member lifts
along any of its divisors, and the lift iterates along the prime factors of `m`.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.3.
-/

namespace MetaMathlibExt

@[expose] public section

/- Coprimality with the sum-formula factor gives integral averages. -/
private theorem averages_integral_of_coprime (params : LucasSequenceParams) (n : ℕ)
    (hn : n ∈ lucasPeriodSet params)
    (hcase : (params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) (n : ℤ)) ∨
      (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) (n : ℤ))) :
    lucasAllAveragesIntegral params n := by
  obtain ⟨hret0, hret1⟩ := (lucasUPeriod_dvd_iff params n n).mp hn.2.2
  have hsum : (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
    rcases hcase with ⟨hab, hcop⟩ | ⟨hab, hcop⟩
    · have hform := (lucasU_sum_formula params n).1 hab
      have hdvd : (n : ℤ) ∣ (params.p - params.q - 1) *
          ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
        rw [hform]
        exact dvd_sub hret1 (dvd_mul_of_dvd_right hret0 _)
      exact hcop.symm.dvd_of_dvd_mul_left hdvd
    · have hform := (lucasU_sum_formula params n).2 hab
      have hdvd : (n : ℤ) ∣ (params.q - 1) *
          ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
        rw [hform]
        exact dvd_sub hret1 (dvd_refl _)
      exact hcop.symm.dvd_of_dvd_mul_left hdvd
  exact (lcm_mem_lucasAverageSet params n n n ⟨hn, hsum⟩ ⟨hn, hsum⟩ dvd_rfl).2.2.1

/- The lift iterates along the prime factors of the multiplier. -/
private theorem mul_mem_of_primeFactors_aux (params : LucasSequenceParams) (n : ℕ)
    (hn : n ∈ lucasPeriodSet params) (m : ℕ) (hm : 0 < m)
    (hmn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∣ n) :
    m * n ∈ lucasPeriodSet params ∧
      (lucasAllAveragesIntegral params n → lucasAllAveragesIntegral params (m * n)) := by
  revert hm hmn
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmn
    by_cases hm1 : m = 1
    · subst hm1
      simp only [one_mul]
      exact ⟨hn, fun h => h⟩
    · obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
      have hpn : p ∣ n := hmn p hpprime hpdvd
      have hppos : 0 < p := hpprime.pos
      have hplt : 1 < p := hpprime.one_lt
      have hdiv : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
      have hle : p ≤ m := Nat.le_of_dvd hm hpdvd
      have hqpos : 0 < m / p := Nat.div_pos hle hppos
      have hqlt : m / p < m := Nat.div_lt_self hm hplt
      have hqdvd : m / p ∣ m := ⟨p, by rw [mul_comm]; exact hdiv.symm⟩
      have hqmn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m / p → ℓ ∣ n :=
        fun ℓ hℓ h => hmn ℓ hℓ (h.trans hqdvd)
      obtain ⟨hmem, havg⟩ := ih (m / p) hqlt hqpos hqmn
      have hpmem : p ∣ m / p * n := hpn.trans (dvd_mul_left n (m / p))
      have heq : m * n = p * (m / p * n) := by
        conv_lhs => rw [← hdiv]
        rw [Nat.mul_assoc]
      rw [heq]
      refine ⟨?_, fun havg_n => ?_⟩
      · have h := lift_mem_lucasPeriodSet_of_dvd params (m / p * n) p hmem hppos hpmem
        rwa [mul_comm (m / p * n) p] at h
      · have havg' := havg havg_n
        have h := (lift_full_of_mem_lucasPeriodSet_of_dvd params (m / p * n) p hmem
          havg' hppos hpmem).2
        rwa [mul_comm (m / p * n) p] at h

/-- **Multiplying a member of $S(U)$ by a number with no new prime factors.** Let $P, Q$ be
integers with $Q \ne 0$, let $U = U(P, Q)$ be their Lucas sequence, write $a = P$ and $b = -Q$, and
let $S(U)$ be the set of positive integers $n$ coprime to $Q$ whose period $\pi_U(n)$ modulo $n$
divides $n$. Let $m > 0$ and $n \in S(U)$ be such that every prime divisor of $m$ divides $n$.
Then $m n \in S(U)$. If moreover $a + b - 1 \ne 0$ and $\gcd(a + b - 1, n) = 1$, or $a + b - 1 = 0$
and $\gcd(-b - 1, n) = 1$, then $m n$ lies in $S'(U)$, the set of $t \in S(U)$ with
$t \mid U_1 + \dots + U_t$, and $m n$ divides $w_1 + \dots + w_{mn}$ for every integer sequence
$w$ with $w_{k+2} = a w_{k+1} + b w_k$ for all $k \ge 0$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.3
(`integers-2024-A36-cor-2-3`). -/
public theorem mul_mem_lucasPeriodSet_of_primeFactors (params : LucasSequenceParams)
    (m n : ℕ) (hm : 0 < m) (hn : n ∈ lucasPeriodSet params)
    (hmn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∣ n) :
    m * n ∈ lucasPeriodSet params ∧
    ((params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) (n : ℤ)) ∨
        (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) (n : ℤ)) →
      m * n ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params (m * n))
    := by
  obtain ⟨hmem, havg⟩ := mul_mem_of_primeFactors_aux params n hn m hm hmn
  refine ⟨hmem, fun hcase => ?_⟩
  have havg_n := averages_integral_of_coprime params n hn hcase
  have havg_mn := havg havg_n
  exact ⟨⟨hmem, havg_mn _ (lucasU_add_two params)⟩, havg_mn⟩

end

end MetaMathlibExt
