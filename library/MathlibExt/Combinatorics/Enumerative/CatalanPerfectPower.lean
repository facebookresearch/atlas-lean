/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/NumberTheory/Bertrand.lean` (Mathlib):
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Patrick Stevens, Bolton Bailey
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace MetaMathlibExt

/-! # Catalan numbers are never perfect powers
-/

-- For positive `n`, a bound on the contribution of primes `≤ 2 * n / 3` to
-- `centralBinom n`, extracted from the proof of `centralBinom_le_of_no_bertrand_prime`.
-- Counting primes in `(1, √(2n)]` instead of `[1, √(2n)]` saves a factor of `2n` for `n + 1`.
open Nat in
private theorem prod_small_le (n : ℕ) (n2_pos : 0 < 2 * n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (Nat.centralBinom n).factorization p
      ≤ (2 * n) ^ (Nat.sqrt (2 * n) - 1) * 4 ^ (2 * n / 3) := by
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have hS : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← hS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply Nat.mul_le_mul
  · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le n2_pos
    rw [Finset.prod_const, ← Nat.card_Ioc]
    refine Nat.pow_le_pow_right n2_pos (Finset.card_le_card fun p hp => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

-- If no prime lies in `(n + 1, 2 * n]`, then `centralBinom n` is small.
-- The only possible prime factor above `2 * n / 3` is `n + 1`.
open Nat in
private theorem centralBinom_le' (n : ℕ) (n_large : 2 < n)
    (no_prime : ∀ p : ℕ, p.Prime → n + 1 < p → 2 * n < p) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have hIco : ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1),
      p ^ (Nat.centralBinom n).factorization p
      = (n + 1) ^ (Nat.centralBinom n).factorization (n + 1) := by
    apply Finset.prod_eq_single_of_mem (n + 1)
    · rw [Finset.mem_Ico]; omega
    · intro p hp hpne
      rw [Finset.mem_Ico] at hp
      rcases em p.Prime with hpp | hpp
      · rcases Nat.lt_or_ge n p with hpn | hpn
        · exact absurd (no_prime p hpp (by omega)) (by omega)
        · rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hpn (by omega),
            pow_zero]
      · rw [factorization_eq_zero_of_not_prime _ hpp, pow_zero]
  conv_lhs => rw [← prod_pow_factorization_centralBinom n, Finset.range_eq_Ico,
    ← Finset.prod_Ico_consecutive _ (Nat.zero_le _) (show 2 * n / 3 + 1 ≤ 2 * n + 1 by omega)]
  rw [← Finset.range_eq_Ico, hIco]
  have n2_pos : 0 < 2 * n := by omega
  refine (Nat.mul_le_mul (prod_small_le n n2_pos) (pow_factorization_choose_le n2_pos)).trans_eq ?_
  rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel (Nat.sqrt_pos.mpr n2_pos)]

-- For `n ≥ 512` there is a prime `p` with `n + 1 < p ≤ 2 * n`.
open Nat in
private theorem exists_prime_eventually (n : ℕ) (n_large : 512 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n + 1 < p ∧ p ≤ 2 * n := by
  have H : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n (by omega)
  contrapose! H
  refine (Nat.mul_le_mul_left n (centralBinom_le' n (by omega) H)).trans ?_
  rw [← mul_assoc]
  exact bertrand_main_inequality n_large

/-- For `3 ≤ n` there is a prime `p` with `n + 1 < p ≤ 2 * n`.
For `n < 512` this is covered by an explicit list of primes; for `n ≥ 512`
it follows from `exists_prime_eventually`. -/
private theorem exists_prime_gt_succ_le_two_mul (n : ℕ) (hn : 3 ≤ n) :
    ∃ p, Nat.Prime p ∧ n + 1 < p ∧ p ≤ 2 * n := by
  rcases Nat.lt_or_ge n 512 with h | h
  · rcases Nat.lt_or_ge n 4 with ha | ha
    · exact ⟨5, by norm_num, by omega, by omega⟩
    rcases Nat.lt_or_ge n 6 with hb | hb
    · exact ⟨7, by norm_num, by omega, by omega⟩
    rcases Nat.lt_or_ge n 10 with hc | hc
    · exact ⟨11, by norm_num, by omega, by omega⟩
    rcases Nat.lt_or_ge n 12 with hd | hd
    · exact ⟨13, by norm_num, by omega, by omega⟩
    rcases Nat.lt_or_ge n 22 with he | he
    · exact ⟨23, by norm_num, by omega, by omega⟩
    rcases Nat.lt_or_ge n 36 with hf | hf
    · exact ⟨37, by norm_num, by omega, by omega⟩
    rcases Nat.lt_or_ge n 70 with hg | hg
    · exact ⟨71, by norm_num, by omega, by omega⟩
    rcases Nat.lt_or_ge n 136 with hi | hi
    · exact ⟨137, by norm_num, by omega, by omega⟩
    rcases Nat.lt_or_ge n 262 with hj | hj
    · exact ⟨263, by norm_num, by omega, by omega⟩
    exact ⟨523, by norm_num, by omega, by omega⟩
  · exact exists_prime_eventually n h

/--
**Catalan numbers other than $1$ are not perfect powers.** For every natural number $n \ge 2$, the
$n$-th Catalan number $C_n$ is not a perfect power: there are no natural numbers $m$ and $k$
with $k \ge 2$ and $C_n = m^k$.

The proof of Checcoli and D'Adderio checks small cases directly, and for $n \ge 6$ uses a prime
$p$ with $n + 2 \le p < 2n$, which exists by Ramanujan's theorem and divides $C_n$ exactly once,
so $C_n = m^k$ with $k \ge 2$ is impossible.

Proves `Wanted` entry `catalan_not_perfect_power`.

Source: Nathaniel Benjamin, Grant Fickes, Eugene Fiorini,
Edgar Jaramillo Rodriguez, Eric Jovinelly, and Tony W. H. Wong,
"Primes and Perfect Powers in the Catalan Triangle,"
Journal of Integer Sequences 22 (2019), Article 19.7.6,
Theorem [Checcoli–D'Adderio] (label `c_nn not power`), lines 148–150,
https://cs.uwaterloo.ca/journals/JIS/VOL22/Fiorini/fiorini3.tex
-/
theorem catalan_not_perfect_power
    (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ m k : ℕ, 2 ≤ k ∧ catalan n = m ^ k := by
  rintro ⟨m, k, hk, hmk⟩
  rcases Nat.lt_or_ge n 3 with hlt | hn3
  · -- `n = 2`: `catalan 2 = 2` is not a perfect power.
    interval_cases n
    rw [catalan_two] at hmk
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · rw [zero_pow (show k ≠ 0 by omega)] at hmk; exact absurd hmk (by norm_num)
      · rw [one_pow] at hmk; exact absurd hmk (by norm_num)
    · have h4 : (4 : ℕ) ≤ m ^ k :=
        le_trans (by norm_num : (4 : ℕ) ≤ 2 ^ 2)
          (le_trans (Nat.pow_le_pow_right (by norm_num) hk) (Nat.pow_le_pow_left hm k))
      omega
  · -- `n ≥ 3`: pick a prime `n + 1 < p ≤ 2 * n`; then `v_p (catalan n) = 1`.
    obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_gt_succ_le_two_mul n hn3
    have hcb : Nat.centralBinom n = (n + 1) * m ^ k := by
      rw [← succ_mul_catalan_eq_centralBinom n, hmk]
    have hmk0 : m ^ k ≠ 0 := by
      rw [← hmk]
      intro h
      have hsucc := succ_mul_catalan_eq_centralBinom n
      rw [h, mul_zero] at hsucc
      exact (Nat.centralBinom_pos n).ne' hsucc.symm
    have hcbne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hle1 : (Nat.centralBinom n).factorization p ≤ 1 := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.factorization_choose_le_one (by nlinarith [hlo])
    have hdvd : p ∣ Nat.centralBinom n := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact hp.dvd_choose (by omega) (by omega) hhi
    have hpos : 0 < (Nat.centralBinom n).factorization p :=
      hp.factorization_pos_of_dvd hcbne hdvd
    have hcard1 : (Nat.centralBinom n).factorization p = 1 := by omega
    have h_np1_zero : (n + 1).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hfmul : ((n + 1) * m ^ k).factorization p
        = (n + 1).factorization p + (m ^ k).factorization p := by
      rw [Nat.factorization_mul (by omega) hmk0, Finsupp.add_apply]
    have hfpow : (m ^ k).factorization p = k * m.factorization p := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hone : k * m.factorization p = 1 := by
      have : (1 : ℕ) = k * m.factorization p := by
        rw [← hcard1, hcb, hfmul, h_np1_zero, hfpow, zero_add]
      omega
    have hkdvd : k ∣ 1 := ⟨m.factorization p, hone.symm⟩
    have := Nat.le_of_dvd one_pos hkdvd
    omega

end MetaMathlibExt
