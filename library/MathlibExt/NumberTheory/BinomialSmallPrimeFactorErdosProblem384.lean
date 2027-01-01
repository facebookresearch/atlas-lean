/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.PrimeInterval.Nagura

/-!
# Small prime factors of binomial coefficients (Erdős Problem 384)

By symmetry suppose `2 * k ≤ n`. If there is no small prime divisor, Kummer's criterion
forces `C(⌊n/2⌋, ⌊k/2⌋)` to divide `C(k, ⌊k/2⌋)`. Comparing sizes leaves only the two
middle cases `n = 2k` and `n = 2k + 1`. The even case is immediate. In the odd case we
force a carry using Nagura's theorem for large `k` and explicit prime powers for small `k`.

The problem and its credits come from UnsolvedMath record UM-30006848 (`EP-384`),
`ulamai/UnsolvedMath` v1.8.0, CC BY 4.0 (not read; unverified). The corresponding
formal-conjectures statement is `ErdosProblems/384.lean` (not read; unverified).
No code from that formalization is used here. We use the non-strict bound: the strict
version already fails for `C(4, 2) = 6` and `C(6, 2) = 15`.
-/

namespace MathlibExt.NumberTheory.BinomialSmallPrimeFactorErdosProblem384Wanted

open Finset

/-- Erdős Problem 384 (Erdős and Selfridge): if `1 < k < n - 1`, then `n.choose k` has a prime
factor `p ≤ n / 2`, except for `C(7, 3) = C(7, 4) = 5 · 7`. -/
@[expose] public def binomialHasPrimeFactorAtMostHalf : Prop :=
  ∀ n k : ℕ, 1 < k → k + 1 < n → (n, k) ≠ (7, 3) → (n, k) ≠ (7, 4) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p ≤ n

private lemma no_carry {n k p : ℕ} (hkn : k ≤ n) (hp : p.Prime) (h : ¬p ∣ n.choose k)
    (i : ℕ) (hi : 0 < i) : k % p ^ i + (n - k) % p ^ i < p ^ i := by
  have hz := Nat.factorization_eq_zero_of_not_dvd h
  rw [Nat.factorization_choose hp hkn (show Nat.log p n < Nat.log p n + i + 1 by omega),
    card_eq_zero, filter_eq_empty_iff] at hz
  exact lt_of_not_ge (hz (mem_Ico.mpr (by omega)))

-- A carry after halving means the residues of k and m modulo 2q sum to at least 2q.
-- With no carry modulo q, both residues must be in the upper half. The endpoint 2q - 1
-- for k would force the residue q for m, making both numbers odd.
private lemma half_carry {k m q : ℕ} (ho : Odd q) (h₂ : k % 2 + m % 2 < 2)
    (hq : k % q + m % q < q) (hc : q ≤ k / 2 % q + m / 2 % q) :
    q ≤ k / 2 % q + (k - k / 2) % q := by
  have split (x : ℕ) : x % 2 + 2 * (x / 2 % q) = x % q ∨
      x % 2 + 2 * (x / 2 % q) = x % q + q := by
    rw [← Nat.mod_mul, mul_comm 2 q, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one (x / q) with h | h <;> simp [h]
  have hk := split k
  have hm := split m
  have hodd := Nat.odd_iff.mp ho
  have hu : k / 2 % q + k % 2 < q := by omega
  rw [show k - k / 2 = k / 2 + k % 2 by omega, ← Nat.mod_add_mod, Nat.mod_eq_of_lt hu]
  omega

private lemma half_choose_dvd {n k : ℕ} (hk : 1 < k) (hkn : 2 * k ≤ n)
    (h : ∀ p : ℕ, p.Prime → 2 * p ≤ n → ¬p ∣ n.choose k) :
    (n / 2).choose (k / 2) ∣ k.choose (k / 2) := by
  have h₂ := no_carry (by omega : k ≤ n) Nat.prime_two (h 2 Nat.prime_two (by omega))
  have hpar : k % 2 + (n - k) % 2 < 2 := by simpa using h₂ 1 (by decide)
  have hhalf : n / 2 - k / 2 = (n - k) / 2 := by omega
  apply (Nat.factorization_prime_le_iff_dvd (Nat.choose_ne_zero (by omega))
    (Nat.choose_ne_zero (by omega))).mp
  intro p hp
  by_cases hlarge : n / 2 < p
  · rw [Nat.factorization_choose_eq_zero_of_lt hlarge]
    exact Nat.zero_le _
  have hb := Nat.lt_succ_self (Nat.log p (n / 2))
  have hb' := (Nat.log_mono_right (by omega : k ≤ n / 2)).trans_lt hb
  rw [Nat.factorization_choose hp (by omega) hb, hhalf,
    Nat.factorization_choose hp (by omega) hb']
  -- Every carry on the left also occurs at the same power on the right.
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hc⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  rcases hp.eq_two_or_odd' with rfl | ho
  · -- A binary carry after halving would already be a carry one place higher.
    have hnext := h₂ (i + 1) (by omega)
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul] at hnext
    omega
  exact half_carry ho.pow hpar (no_carry (by omega) hp (h p hp (by omega)) i
    (mem_Ico.mp hi).1) hc

private lemma eq_two_mul_add_one {n k : ℕ} (hk : 1 < k) (hkn : 2 * k ≤ n)
    (h : ∀ p : ℕ, p.Prime → 2 * p ≤ n → ¬p ∣ n.choose k) : n = 2 * k + 1 := by
  have hle := Nat.le_of_dvd (Nat.choose_pos (by omega)) (half_choose_dvd hk hkn h)
  have hn : n / 2 ≤ k := by
    by_contra! hlt
    have hsucc := (Nat.choose_le_choose (k / 2) hlt).trans hle
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k / 2 = j + 1 := ⟨k / 2 - 1, by omega⟩
    rw [hj, Nat.choose_succ_succ] at hsucc
    exact (not_lt_of_ge hsucc) (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega : j ≤ k)))
  by_contra hne
  have heq : n = 2 * k := by omega
  apply h 2 Nat.prime_two (by omega)
  rw [heq, ← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.two_dvd_centralBinom_of_one_le (by omega)

-- For small k the intervals (k + 1, 2k + 1] contain powers of two unless k + 1 is
-- itself a power of two. The gaps at 7, 15 and 31 are covered by 9, 25 and 49.
private lemma small_middle {k : ℕ} (hk : 1 < k) (hlt : k < 49)
    (h : ∀ p : ℕ, p.Prime → p ≤ k → ¬p ∣ (2 * k + 1).choose k) : k = 3 := by
  have gap (p i : ℕ) (hp : p.Prime) (hi : 0 < i) :
      p ≤ k → k + 1 < p ^ i → 2 * k + 1 < p ^ i := by
    intro hpk hlt
    have hn := no_carry (by omega : k ≤ 2 * k + 1) hp (h p hp hpk) i hi
    rw [Nat.mod_eq_of_lt (by omega : k < p ^ i),
      Nat.mod_eq_of_lt (by omega : 2 * k + 1 - k < p ^ i)] at hn
    omega
  have h₂ := gap 2 2 Nat.prime_two (by decide)
  have h₃ := gap 2 3 Nat.prime_two (by decide)
  have h₄ := gap 2 4 Nat.prime_two (by decide)
  have h₅ := gap 2 5 Nat.prime_two (by decide)
  have h₆ := gap 2 6 Nat.prime_two (by decide)
  have h9 := gap 3 2 (by decide) (by decide)
  have h25 := gap 5 2 (by decide) (by decide)
  have h49 := gap 7 2 (by decide) (by decide)
  omega

private lemma small_prime_of_two_mul_le {n k : ℕ} (hk : 1 < k) (hkn : 2 * k ≤ n)
    (hne : (n, k) ≠ (7, 3)) : ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p ≤ n := by
  by_contra hnone
  have h (p : ℕ) (hp : p.Prime) (hp' : 2 * p ≤ n) (hd : p ∣ n.choose k) : False :=
    hnone ⟨p, hp, hd, hp'⟩
  obtain rfl := eq_two_mul_add_one hk hkn h
  by_cases hlt : k < 49
  · have he := small_middle hk hlt (fun p hp hpk ↦ h p hp (by omega))
    exact hne (by rw [he])
  -- A prime between (k + 1)/2 and (2k + 1)/3 gives a carry already modulo p.
  have hk49 : (49 : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hlt
  obtain ⟨p, hp, hlo, hhi⟩ :=
    NaguraPrimeGapWanted.nagura_prime_gap (((k : ℝ) + 1) / 2) (by linarith)
  have hl : k + 1 < 2 * p := by exact_mod_cast (show (k : ℝ) + 1 < 2 * p by linarith)
  have hu : 3 * p ≤ 2 * k + 1 := by
    exact_mod_cast (show 3 * (p : ℝ) ≤ 2 * k + 1 by linarith)
  have hn := no_carry (by omega : k ≤ 2 * k + 1) hp (h p hp (by omega)) 1 (by decide)
  rw [pow_one, Nat.mod_eq_sub_mod (by omega : p ≤ k), Nat.mod_eq_of_lt (by omega : k - p < p),
    Nat.mod_eq_sub_mod (by omega : p ≤ 2 * k + 1 - k), Nat.mod_eq_of_lt (by omega)] at hn
  omega

/-- Erdős Problem 384 (Erdős and Selfridge), non-strict bound. If `1 < k < n - 1` and
`(n, k)` is neither `(7, 3)` nor `(7, 4)`, then `C(n, k)` has a prime divisor `p ≤ n/2`.
The two excluded coefficients both equal `35 = 5 · 7`; the theorem does not assert their
exceptionality. The case `2k > n` follows by symmetry.

Source: T. F. Bloom, Erdős Problems, Problem #384, https://www.erdosproblems.com/384
(status PROVED (LEAN)) (not read; unverified). Resolution for `2k ≤ n`:
[E. F. Ecklund, Jr., *On prime divisors of the binomial coefficient*, Pacific J. Math. 29
(1969), 267–270 (Theorem)][ecklund1969prime] (not read; unverified). -/
public theorem binomialHasPrimeFactorAtMostHalf_holds : binomialHasPrimeFactorAtMostHalf := by
  intro n k hk hkn h₃ h₄
  by_cases hle : 2 * k ≤ n
  · exact small_prime_of_two_mul_le hk hle h₃
  rw [← Nat.choose_symm (by omega : k ≤ n)]
  apply small_prime_of_two_mul_le (by omega) (by omega)
  intro he
  simp only [Prod.mk.injEq] at he
  exact h₄ (Prod.ext he.1 (by change k = 4; omega))

end MathlibExt.NumberTheory.BinomialSmallPrimeFactorErdosProblem384Wanted
