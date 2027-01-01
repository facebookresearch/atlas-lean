/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Comparing prime-power divisors of factorials

The proofs are adapted from an earlier formalization of D. Levy,
*On the sizes of the maximal prime powers divisors of factorials* (2026), arXiv:2601.03414v3.

Levy proved eventual dominance for each smaller prime uniformly over all larger
primes, the corollary for the prime 2, and the sharp threshold for twin primes.
The explicit cutoff for arbitrary ordered prime pairs and the exact bad-set
characterization are extensions proved in an earlier formalization.
-/

public section

namespace Nat

private theorem pow_add_two_sub_one_le_self_pow (j : ℕ) (hj : 2 ≤ j) :
    (j + 2) ^ (j - 1) ≤ j ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    let m := j * (j + 3)
    have hbase : (j + 1) * (j + 2) = m + 2 := by dsimp [m]; ring
    -- In the Bernoulli bound for `(m + 2)^j`, the linear term accounts for the factor `(j + 2)/(j + 1)`.
    have hbern := pow_add_mul_le_add_pow (R := ℕ) (a := m) (b := 2) (Nat.zero_le _) (Nat.zero_le _) j
    have hm : m ≤ 2 * j * (j + 1) := by dsimp [m]; nlinarith
    have hmPow : m ^ j = m ^ (j - 1) * m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hmul := Nat.mul_le_mul_left (m ^ (j - 1)) hm
    have hstep : (j + 2) * m ^ j ≤ (j + 1) * (m + 2) ^ j := calc
      _ ≤ (j + 1) * (m ^ j + j * m ^ (j - 1) * 2) := by
        rw [hmPow]
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ hbern
    have hsuccPow : (j + 2) ^ j = (j + 2) ^ (j - 1) * (j + 2) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hratio : j ^ j * (j + 3) ^ j ≤ (j + 1) ^ (j + 1) * (j + 2) ^ (j - 1) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < j + 2 by omega)
      calc
        _ = (j + 2) * m ^ j := by rw [← mul_pow]
        _ ≤ (j + 1) * (m + 2) ^ j := hstep
        _ = _ := by rw [← hbase, mul_pow, hsuccPow, pow_succ (j + 1) j]; ring
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := j) (by omega : 0 < j))
    exact hratio.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left ((j + 1) ^ (j + 1)) ih)

private theorem succ_pow_le_pow_succ {m k : ℕ} (hmk : k + 1 ≤ m) :
    (m + 1) ^ k ≤ m ^ (k + 1) := by
  have hm : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
  -- The Bernoulli lower bound for `m^(k + 1)` is `(m + 1)^k * (m - k)`.
  have hbern := pow_add_mul_le_add_pow (b := (-1 : ℤ)) hm (by omega) (k + 1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, add_neg_cancel_right, pow_succ] at hbern
  have hcoeff : (0 : ℤ) ≤ (m : ℤ) - (k : ℤ) - 1 := by omega
  have hrem := mul_nonneg (pow_nonneg hm k) hcoeff
  have hle : ((m : ℤ) + 1) ^ k ≤ (m : ℤ) ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  exact_mod_cast hle

private theorem pow_lt_pow_of_lt_mul_succ {p q j a : ℕ}
    (hj : 0 < j) (hja : j < a) (ha : a < p) (hblock : j * q < (a + 1) * p) :
    q ^ j < p ^ a := by
  have hp : 0 < p := by omega
  have hap : a + 1 ≤ p := by omega
  have hpow : (a + 1) ^ j ≤ j ^ j * p ^ (a - j) := by
    by_cases hjle : 2 * j ≤ a
    · calc
        (a + 1) ^ j ≤ p ^ j := Nat.pow_le_pow_left hap j
        _ ≤ p ^ (a - j) := Nat.pow_le_pow_right hp (by omega)
        _ ≤ j ^ j * p ^ (a - j) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hj)
    · have hbridge (b : ℕ) (hlo : j + 1 ≤ b) (hhi : b < 2 * j) :
          (b + 1) ^ (2 * j - b) ≤ (j + 2) ^ (j - 1) := by
        induction b, hlo using Nat.le_induction with
        | base => rw [show 2 * j - (j + 1) = j - 1 by omega]
        | succ b _ ih =>
          have he : 2 * j - (b + 1) + 1 = 2 * j - b := by omega
          have hstep := succ_pow_le_pow_succ (m := b + 1) (k := 2 * j - (b + 1)) (by omega)
          rw [he] at hstep
          exact hstep.trans (ih (by omega))
      have hsplit : j = (2 * j - a) + (a - j) := by omega
      calc
        (a + 1) ^ j = (a + 1) ^ (2 * j - a) * (a + 1) ^ (a - j) := by rw [← pow_add, ← hsplit]
        _ ≤ j ^ j * p ^ (a - j) := Nat.mul_le_mul
          ((hbridge a (by omega) (by omega)).trans (pow_add_two_sub_one_le_self_pow j (by omega)))
          (Nat.pow_le_pow_left hap _)
  apply (Nat.mul_lt_mul_left (Nat.pow_pos (n := j) hj)).mp
  calc
    j ^ j * q ^ j = (j * q) ^ j := (mul_pow ..).symm
    _ < ((a + 1) * p) ^ j := Nat.pow_lt_pow_left hblock hj.ne'
    _ = (a + 1) ^ j * p ^ j := mul_pow ..
    _ ≤ (j ^ j * p ^ (a - j)) * p ^ j := Nat.mul_le_mul_right _ hpow
    _ = j ^ j * p ^ a := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hja.le]

private theorem pow_factorization_factorial_le_pow_iff_exists_of_lt_sq {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : n < p ^ 2) :
    p ^ n.factorial.factorization p ≤ q ^ n.factorial.factorization q ↔
      ∃ j : ℕ, j * q ≤ n ∧ n < (j + 1) * p := by
  have hnq : n < q ^ 2 := hn.trans_le (Nat.pow_le_pow_left hpq.le _)
  rw [factorization_factorial hp (Nat.log_lt_of_lt_pow' (by norm_num) hn),
    factorization_factorial hq (Nat.log_lt_of_lt_pow' (by norm_num) hnq)]
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
  constructor
  · intro hbad
    have hle := Nat.div_le_div_left (a := n) hpq.le hp.pos
    have hfloor : n / p = n / q := by
      by_contra hne
      have hlt : n / q < n / p := lt_of_le_of_ne hle (Ne.symm hne)
      have hpow : q ^ (n / q) < p ^ (n / p) := by
        by_cases hz : n / q = 0
        · rw [hz, pow_zero]
          exact Nat.one_lt_pow (by omega) hp.one_lt
        · exact pow_lt_pow_of_lt_mul_succ (Nat.pos_of_ne_zero hz) hlt
            ((Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa only [pow_two] using hn))
            ((Nat.div_mul_le_self n q).trans_lt ((Nat.div_lt_iff_lt_mul hp.pos).1 (Nat.lt_succ_self _)))
      exact (not_le_of_gt hpow) hbad
    refine ⟨n / q, Nat.div_mul_le_self n q, ?_⟩
    rw [← hfloor]
    exact (Nat.div_lt_iff_lt_mul hp.pos).1 (Nat.lt_succ_self (n / p))
  · rintro ⟨j, hjq, hjp⟩
    have hdiv (r : ℕ) (hr : 0 < r) (hl : j * r ≤ n) (hu : n < (j + 1) * r) : n / r = j := by
      apply (Nat.div_eq_iff hr).2
      rw [Nat.add_mul, Nat.one_mul] at hu
      exact ⟨hl, by omega⟩
    rw [hdiv p hp.pos ((Nat.mul_le_mul_left j hpq.le).trans hjq) hjp,
      hdiv q hq.pos hjq (hjp.trans_le (Nat.mul_le_mul_left (j + 1) hpq.le))]
    exact Nat.pow_le_pow_left hpq.le j

end Nat

namespace FactorialPrimePowerComparison

open Nat

private theorem two_mul_mul_floor_ratio_aux
    (p A B : ℕ) (hp : 2 ≤ p) (hApos : 1 ≤ A) (hBle : B ≤ p - 1) :
    2 * p * ((A * p + B) * p + (p - 1)) ≤
      (2 * p ^ 2 - 1) * (A * (p + 1) + B) := by
  have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hAz : (1 : ℤ) ≤ A := by exact_mod_cast hApos
  have hp1 : 1 ≤ p := by omega
  have hBz' : (B : ℤ) ≤ (p - 1 : ℕ) := by exact_mod_cast hBle
  have hBz : (B : ℤ) ≤ (p : ℤ) - 1 := by
    simpa [Nat.cast_sub hp1] using hBz'
  have hkey_z :
      (2 : ℤ) * p * (((A : ℤ) * p + B) * p + (p - 1)) ≤
        (2 * (p : ℤ) ^ 2 - 1) * ((A : ℤ) * (p + 1) + B) := by
    have hcoeff : (0 : ℤ) ≤ 2 * (p : ℤ) ^ 2 - p - 1 := by nlinarith
    have hnonneg1 : (0 : ℤ) ≤
        ((A : ℤ) - 1) * (2 * (p : ℤ) ^ 2 - p - 1) := by
      exact mul_nonneg (sub_nonneg.mpr hAz) hcoeff
    have hnonneg2 : (0 : ℤ) ≤ (p : ℤ) - 1 - B := by linarith
    have hdiff :
        (2 * (p : ℤ) ^ 2 - 1) * ((A : ℤ) * (p + 1) + B) -
          2 * p * (((A : ℤ) * p + B) * p + (p - 1)) =
        ((A : ℤ) - 1) * (2 * (p : ℤ) ^ 2 - p - 1) +
          ((p : ℤ) - 1 - B) := by
      ring
    rw [← sub_nonneg, hdiff]
    exact add_nonneg hnonneg1 hnonneg2
  apply Int.ofNat_le.mp
  have hcoef : 1 ≤ 2 * p ^ 2 := by nlinarith [hp]
  change ((2 * p * ((A * p + B) * p + (p - 1)) : ℕ) : ℤ) ≤
    (((2 * p ^ 2 - 1) * (A * (p + 1) + B) : ℕ) : ℤ)
  norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_sub hp1, Nat.cast_sub hcoef]
  simpa [pow_two] using hkey_z

private theorem two_mul_mul_le_uniform_floor_ratio
    (p n : ℕ) (hp : 2 ≤ p) (hn : p ^ 2 ≤ n) :
    2 * p * n ≤ (2 * p ^ 2 - 1) * (n / p + n / p ^ 2) := by
  let a := n / p
  let A := n / p ^ 2
  let B := a % p
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ p := by omega
  have hAeq : a / p = A := by
    simp [a, A, Nat.div_div_eq_div_mul, pow_two]
  have ha : a = A * p + B := by
    calc
      a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
      _ = p * A + B := by rw [hAeq]
      _ = A * p + B := by rw [Nat.mul_comm p A]
  have hApos : 1 ≤ A :=
    Nat.div_pos hn (Nat.pow_pos (n := 2) hp0)
  have hBle : B ≤ p - 1 := by
    have hBlt : B < p := Nat.mod_lt a hp0
    omega
  have hnmod : n % p ≤ p - 1 := by
    have := Nat.mod_lt n hp0
    omega
  have hn_decomp : n = p * a + n % p := (Nat.div_add_mod n p).symm
  have hn_bound : n ≤ (A * p + B) * p + (p - 1) := by
    rw [hn_decomp, ha]
    nlinarith [hnmod]
  have hsum : n / p + n / p ^ 2 = A * (p + 1) + B := by
    change a + A = A * (p + 1) + B
    rw [ha]
    ring
  calc
    2 * p * n ≤ 2 * p * ((A * p + B) * p + (p - 1)) :=
      Nat.mul_le_mul_left (2 * p) hn_bound
    _ ≤ (2 * p ^ 2 - 1) * (A * (p + 1) + B) :=
      two_mul_mul_floor_ratio_aux p A B hp hApos hBle
    _ = (2 * p ^ 2 - 1) * (n / p + n / p ^ 2) := by rw [hsum]

private theorem sum_div_pow_le_factorization_factorial {p n : ℕ} (hp : p.Prime) (b : ℕ) :
    (∑ i ∈ Finset.Ico 1 b, n / p ^ i) ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p n < max b (Nat.log p n + 1) from
    (Nat.lt_succ_self _).trans_le (le_max_right _ _))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (le_max_left _ _))
    (fun _ _ _ => Nat.zero_le _)

private theorem factorial_prime_power_lt_of_certificate {p q A B n : ℕ} (hp : p.Prime)
    (hn : p ≤ n) (hB : 0 < B) (hbase : q ^ B < p ^ A)
    (hratio : A * n.factorial.factorization q ≤ B * n.factorial.factorization p) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  let a := n.factorial.factorization p
  let b := n.factorial.factorization q
  change q ^ b < p ^ a
  by_cases hb : b = 0
  · have ha : 0 < a := hp.factorization_pos_of_dvd (Nat.factorial_ne_zero n) (Nat.dvd_factorial hp.pos hn)
    rw [hb, pow_zero]
    exact Nat.one_lt_pow ha.ne' hp.one_lt
  · apply (Nat.pow_lt_pow_iff_left hB.ne').1
    calc
      (q ^ b) ^ B = (q ^ B) ^ b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm b B]
      _ < (p ^ A) ^ b := Nat.pow_lt_pow_left hbase hb
      _ ≤ (p ^ a) ^ B := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm a B]
        exact Nat.pow_le_pow_right hp.pos hratio

/-- For primes `p, q` with `p ≤ n`, suppose `0 < B` and `q ^ B < p ^ (A * (q - 1))`.
If `B` times the sum of `n / p ^ i` for `1 ≤ i < b` is at least `A * n`, the `p`-part
of `n!` is strictly larger than its `q`-part. -/
private theorem tail_of_floor_bound {p q n A B : ℕ} (b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hn : p ≤ n) (hB : 0 < B) (hbase : q ^ B < p ^ (A * (q - 1)))
    (hfloor : A * n ≤ B * ∑ i ∈ Finset.Ico 1 b, n / p ^ i) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  refine factorial_prime_power_lt_of_certificate hp hn hB hbase ?_
  rw [Nat.mul_assoc, Nat.sub_one_mul_factorization_factorial hq]
  exact (Nat.mul_le_mul_left A (Nat.sub_le _ _)).trans
    (hfloor.trans (Nat.mul_le_mul_left B (sum_div_pow_le_factorization_factorial hp b)))

private theorem tail_from_uniform_power_comparison {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hbase : q ^ (2 * p ^ 2 - 1) < p ^ (2 * p * (q - 1))) (hn : p ^ 2 ≤ n) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  have hp_sq := Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) p
  have hB : 0 < 2 * p ^ 2 - 1 := by have := hp.two_le; omega
  refine tail_of_floor_bound 3 hp hq (hp_sq.trans hn) hB hbase ?_
  simpa [Finset.sum_Ico_succ_top] using two_mul_mul_le_uniform_floor_ratio p n hp.two_le hn

private theorem factorial_prime_power_lt_of_factorization_eq_zero {p q n : ℕ}
    (hp : p.Prime) (hn : p ≤ n) (hq : n < q) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  rw [Nat.factorization_factorial_eq_zero_of_lt hq, pow_zero]
  exact Nat.one_lt_pow
    (hp.factorization_pos_of_dvd (Nat.factorial_ne_zero n) (Nat.dvd_factorial hp.pos hn)).ne' hp.one_lt

private theorem three_tail_finite {q n : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hlo : 9 ≤ n) (hhi : n < 18) :
    q ^ n.factorial.factorization q < (3 : ℕ) ^ n.factorial.factorization 3 := by
  by_cases hqn : q ≤ n
  · have hq5 := hq.five_le_of_ne_two_of_ne_three (by omega) (by omega)
    have hqlt : q < 18 := by omega
    have h3 : Nat.log 3 n < 3 := Nat.log_lt_of_lt_pow' (by norm_num) (by omega)
    have hqlog : Nat.log q n < 2 := Nat.log_lt_of_lt_pow' (by norm_num) (by nlinarith)
    rw [Nat.factorization_factorial Nat.prime_three h3, Nat.factorization_factorial hq hqlog]
    interval_cases n <;> interval_cases q
    all_goals norm_num at hq
    all_goals norm_num [Finset.sum_Ico_succ_top]
  · exact factorial_prime_power_lt_of_factorization_eq_zero Nat.prime_three (by omega) (by omega)

private theorem two_tail_finite_checked :
    ∀ n : Fin 16, 4 ≤ n.1 → ∀ q : Fin 16, q.1.Prime → 2 < q.1 →
      q.1 ^ n.1.factorial.factorization q.1 < (2 : ℕ) ^ n.1.factorial.factorization 2 := by
  intro n hn q hq hq2
  have hnq : Nat.log q.1 n.1 < 4 := Nat.log_lt_of_lt_pow' (by norm_num) <|
    n.isLt.trans_le (Nat.pow_le_pow_left (show 2 ≤ q.1 by omega) 4)
  have hn2 : Nat.log 2 n.1 < 4 := Nat.log_lt_of_lt_pow' (by norm_num) n.isLt
  rw [Nat.factorization_factorial hq hnq, Nat.factorization_factorial Nat.prime_two hn2]
  -- Evaluating the two three-term Legendre sums keeps the bounded kernel check small.
  revert hq2 hq hn q n
  decide +kernel

private theorem two_tail_finite {q n : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hlo : 4 ≤ n) (hhi : n < 16) :
    q ^ n.factorial.factorization q < (2 : ℕ) ^ n.factorial.factorization 2 := by
  by_cases hqn : q ≤ n
  · exact two_tail_finite_checked ⟨n, hhi⟩ hlo ⟨q, hqn.trans_lt hhi⟩ hq hq2
  · exact factorial_prime_power_lt_of_factorization_eq_zero Nat.prime_two (by omega) (by omega)

/-- For `0 < m ≤ q`, if multiplying `m ^ B` by `C` covers `(m + 1) ^ B`, then the same
factor covers the step from `q ^ B` to `(q + 1) ^ B`. -/
private theorem succ_pow_le_mul_of_first_step {m q B C : ℕ} (hm : 0 < m) (hq : m ≤ q)
    (hstep : (m + 1) ^ B ≤ C * m ^ B) : (q + 1) ^ B ≤ C * q ^ B := by
  have hlin : m * (q + 1) ≤ (m + 1) * q := by
    rw [Nat.mul_succ, Nat.succ_mul]
    exact Nat.add_le_add_left hq _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := B) hm)
  calc
    m ^ B * (q + 1) ^ B ≤ (m + 1) ^ B * q ^ B := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hlin B
    _ ≤ C * m ^ B * q ^ B := Nat.mul_le_mul_right _ hstep
    _ = m ^ B * (C * q ^ B) := by rw [Nat.mul_comm C, Nat.mul_assoc]

/-- For positive `p` and `0 < m ≤ q`, the strict comparison `m ^ B < p ^ (A * (m - 1))`
propagates to `q` if `(m + 1) ^ B ≤ p ^ A * m ^ B`. -/
private theorem power_comparison_of_first_step {p m q A B : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hq : m ≤ q) (hbase : m ^ B < p ^ (A * (m - 1))) (hstep : (m + 1) ^ B ≤ p ^ A * m ^ B) :
    q ^ B < p ^ (A * (q - 1)) := by
  induction q, hq using Nat.le_induction with
  | base => exact hbase
  | succ q hq ih =>
    calc
      (q + 1) ^ B ≤ p ^ A * q ^ B := succ_pow_le_mul_of_first_step hm hq hstep
      _ < p ^ A * p ^ (A * (q - 1)) := (Nat.mul_lt_mul_left (Nat.pow_pos hp)).mpr ih
      _ = p ^ (A * ((q + 1) - 1)) := by
        rw [← pow_add, Nat.add_comm, ← Nat.mul_succ, show (q - 1).succ = q by omega,
          Nat.add_sub_cancel]

private theorem three_power_comparison (q : ℕ) (hq : 5 ≤ q) :
    q ^ 13 < (3 : ℕ) ^ (5 * (q - 1)) := by
  apply power_comparison_of_first_step (hq := hq) <;> norm_num

private theorem two_power_comparison (q : ℕ) (hq : 3 ≤ q) :
    q ^ 23 < (2 : ℕ) ^ (19 * (q - 1)) := by
  apply power_comparison_of_first_step (hq := hq) <;> norm_num

private theorem three_tail {q n : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hn : 3 ^ 2 ≤ n) :
    q ^ n.factorial.factorization q < (3 : ℕ) ^ n.factorial.factorization 3 := by
  by_cases hnlarge : 18 ≤ n
  · have hq5 := hq.five_le_of_ne_two_of_ne_three (by omega) (by omega)
    refine tail_of_floor_bound 3 Nat.prime_three hq (by omega) (by norm_num)
      (three_power_comparison q hq5) ?_
    norm_num [Finset.sum_Ico_succ_top]
    omega
  · exact three_tail_finite hq hq3 (by omega) (by omega)

private theorem two_tail {q n : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hn : 2 ^ 2 ≤ n) :
    q ^ n.factorial.factorization q < (2 : ℕ) ^ n.factorial.factorization 2 := by
  by_cases hnlarge : 16 ≤ n
  · refine tail_of_floor_bound 5 Nat.prime_two hq (by omega) (by norm_num)
      (two_power_comparison q (by omega)) ?_
    norm_num [Finset.sum_Ico_succ_top]
    omega
  · exact two_tail_finite hq hq2 (by omega) (by omega)

private theorem two_lt_log_nat_of_eleven_le (p : ℕ) (hp : 11 ≤ p) :
    (2 : ℝ) < Real.log (p : ℝ) := by
  have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp
  rw [Real.lt_log_iff_exp_lt (by linarith), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  calc
    Real.exp 1 * Real.exp 1 < 3 * 3 :=
      mul_lt_mul Real.exp_one_lt_three Real.exp_one_lt_three.le (Real.exp_pos 1) (by norm_num)
    _ < (p : ℝ) := by linarith

private theorem log_add_sub_log_le_div (x c : ℕ) (hx : 0 < x) :
    Real.log ((x + c : ℕ) : ℝ) - Real.log (x : ℝ) ≤ (c : ℝ) / x := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxcR : (0 : ℝ) < (x + c : ℕ) := by exact_mod_cast (by omega : 0 < x + c)
  have hdivpos : (0 : ℝ) < ((x + c : ℕ) : ℝ) / x := div_pos hxcR hxR
  have h := Real.log_le_sub_one_of_pos hdivpos
  rw [Real.log_div hxcR.ne' hxR.ne'] at h
  have heq : (((x + c : ℕ) : ℝ) / x - 1) = (c : ℝ) / x := by
    field_simp [hxR.ne']
    norm_num only [Nat.cast_add]
    ring
  rwa [heq] at h

/-- For `11 ≤ p ≤ x` and `c ≤ 2`, increasing `x` by `c` multiplies its
`(2 * p ^ 2 - 1)`-st power by less than `p ^ (2 * p)`. -/
private theorem pow_add_lt_mul_of_eleven {p x c : ℕ} (hp : 11 ≤ p) (hx : p ≤ x) (hc : c ≤ 2) :
    (x + c) ^ (2 * p ^ 2 - 1) < p ^ (2 * p) * x ^ (2 * p ^ 2 - 1) := by
  let B := 2 * p ^ 2 - 1
  have hp0 : 0 < p := by omega
  have hx0 := hp0.trans_le hx
  have hB : (B : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by exact_mod_cast Nat.sub_le (2 * p ^ 2) 1
  have hgap : (B : ℝ) * (Real.log (x + c : ℕ) - Real.log x) < (2 * p : ℕ) * Real.log p := by
    calc
      _ ≤ (B : ℝ) * (c / (x : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_add_sub_log_le_div x c hx0) (by positivity)
      _ ≤ 2 * (p : ℝ) ^ 2 * (2 / p) := by gcongr; exact_mod_cast hc
      _ = (2 * p : ℕ) * (2 : ℝ) := by push_cast; field_simp
      _ < _ := mul_lt_mul_of_pos_left (two_lt_log_nat_of_eleven_le p hp) (by positivity)
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  rw [mul_sub, sub_lt_iff_lt_add] at hgap
  exact hgap

private theorem large_power_comparison_of_eleven
    (p q : ℕ) (hp : 11 ≤ p) (hq : p + 2 ≤ q) :
    q ^ (2 * p ^ 2 - 1) < p ^ (2 * p * (q - 1)) := by
  have hp0 : 0 < p := by omega
  refine power_comparison_of_first_step hp0 (by omega) hq ?_ ?_
  · apply (pow_add_lt_mul_of_eleven hp le_rfl (le_refl 2)).trans_le
    rw [← pow_add]
    apply Nat.pow_le_pow_right hp0
    rw [show p + 2 - 1 = p + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, ← pow_two]
    omega
  · exact (pow_add_lt_mul_of_eleven hp (by omega) (by norm_num)).le

private theorem five_power_comparison (q : ℕ) (hq : 7 ≤ q) :
    q ^ 49 < (5 : ℕ) ^ (10 * (q - 1)) := by
  apply power_comparison_of_first_step (hq := hq) <;> norm_num

private theorem seven_power_comparison (q : ℕ) (hq : 11 ≤ q) :
    q ^ 97 < (7 : ℕ) ^ (14 * (q - 1)) := by
  apply power_comparison_of_first_step (hq := hq) <;> norm_num

private theorem two_le_prime_gap_of_five_le
    (p q : ℕ) (hpPrime : p.Prime) (hqPrime : q.Prime) (hp : 5 ≤ p) (hpq : p < q) :
    p + 2 ≤ q := by
  by_contra hnot
  have hqle : q ≤ p + 1 := by omega
  have hqeq : q = p + 1 := by omega
  have hpodd : Odd p := hpPrime.odd_of_ne_two (by omega)
  have hqodd : Odd q := hqPrime.odd_of_ne_two (by omega)
  rcases hpodd with ⟨a, rfl⟩
  rcases hqodd with ⟨b, hb⟩
  omega

private theorem prime_ge_eleven_of_five_le_of_ne_five_of_ne_seven
    (p : ℕ) (hpPrime : p.Prime) (hp : 5 ≤ p) (hp5 : p ≠ 5) (hp7 : p ≠ 7) :
    11 ≤ p := by
  by_contra hnot
  have hp_lt : p < 11 := by omega
  interval_cases p <;> norm_num at hpPrime
  all_goals contradiction

private theorem large_prime_power_comparison
    (p q : ℕ) (hpPrime : p.Prime) (hqPrime : q.Prime) (hp : 5 ≤ p) (hpq : p < q) :
    q ^ (2 * p ^ 2 - 1) < p ^ (2 * p * (q - 1)) := by
  have hgap : p + 2 ≤ q := two_le_prime_gap_of_five_le p q hpPrime hqPrime hp hpq
  by_cases hp5 : p = 5
  · subst p
    simpa using five_power_comparison q hgap
  · by_cases hp7 : p = 7
    · subst p
      have hq11 := prime_ge_eleven_of_five_le_of_ne_five_of_ne_seven q hqPrime
        (by omega) (by omega) (by omega)
      simpa using seven_power_comparison q hq11
    · have hp11 : 11 ≤ p := prime_ge_eleven_of_five_le_of_ne_five_of_ne_seven p hpPrime hp hp5 hp7
      exact large_power_comparison_of_eleven p q hp11 hgap

end FactorialPrimePowerComparison

namespace Nat

/-- At and above the square of the smaller prime, its prime-power part of `n!`
is strictly larger than the larger prime's part. -/
theorem pow_factorization_factorial_lt_of_sq_le {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : p ^ 2 ≤ n) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  by_cases hp2 : p = 2
  · subst p
    exact FactorialPrimePowerComparison.two_tail hq hpq hn
  by_cases hp3 : p = 3
  · subst p
    exact FactorialPrimePowerComparison.three_tail hq hpq hn
  exact FactorialPrimePowerComparison.tail_from_uniform_power_comparison hp hq
    (FactorialPrimePowerComparison.large_prime_power_comparison p q hp hq
      (hp.five_le_of_ne_two_of_ne_three hp2 hp3) hpq) hn

private theorem mul_sub_lt_of_mul_lt_succ_mul {p q j : ℕ}
    (hpq : p ≤ q) (hblock : j * q < (j + 1) * p) : j * (q - p) < p := by
  have hsplit : j * p + j * (q - p) = j * q := by rw [← Nat.mul_add, Nat.add_sub_of_le hpq]
  rw [Nat.add_mul, Nat.one_mul] at hblock
  omega

/-- For primes `p < q`, the `p`-part of `n!` is at most the `q`-part exactly when `n`
lies in an interval `[j * q, (j + 1) * p)`. Index `j = 0` gives the initial interval `n < p`. -/
theorem pow_factorization_factorial_le_pow_iff_exists {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    p ^ n.factorial.factorization p ≤ q ^ n.factorial.factorization q ↔
      ∃ j : ℕ, j * q ≤ n ∧ n < (j + 1) * p := by
  by_cases hn : n < p ^ 2
  · exact pow_factorization_factorial_le_pow_iff_exists_of_lt_sq hp hq hpq hn
  have hsq : p ^ 2 ≤ n := Nat.le_of_not_gt hn
  constructor
  · exact fun hbad => ((pow_factorization_factorial_lt_of_sq_le hp hq hpq hsq).not_ge hbad).elim
  · rintro ⟨j, hjq, hjp⟩
    have hgap := mul_sub_lt_of_mul_lt_succ_mul hpq.le (hjq.trans_lt hjp)
    have hjle : j ≤ j * (q - p) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left j (show 1 ≤ q - p by omega)
    have hend : (j + 1) * p ≤ p ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right p (by omega)
    exact (hn (hjp.trans_le hend)).elim

/-- For primes `p < q`, the `p`-part of `n!` is strictly larger than the `q`-part
at and above the cutoff `p * ⌈p / (q - p)⌉`. -/
theorem pow_factorization_factorial_lt_of_mul_ceilDiv_le {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : p * (p ⌈/⌉ (q - p)) ≤ n) :
    q ^ n.factorial.factorization q < p ^ n.factorial.factorization p := by
  by_contra! hbad
  obtain ⟨j, hjq, hjp⟩ := (pow_factorization_factorial_le_pow_iff_exists hp hq hpq).1 hbad
  have hgap := mul_sub_lt_of_mul_lt_succ_mul hpq.le (hjq.trans_lt hjp)
  have hj : j < p ⌈/⌉ (q - p) := by
    by_contra! hj
    have h := (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt hpq)).1 hj
    rw [Nat.mul_comm] at h
    omega
  have hend : (j + 1) * p ≤ p * (p ⌈/⌉ (q - p)) := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left p (show j + 1 ≤ p ⌈/⌉ (q - p) by omega)
  exact (not_lt_of_ge (hend.trans hn)) hjp

/-- For primes `p < q`, the `p`-part of `n!` is at most the `q`-part immediately before the cutoff
`p * ⌈p / (q - p)⌉`. -/
theorem pow_factorization_factorial_ceilDiv_sub_one_le {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    p ^ (p * (p ⌈/⌉ (q - p)) - 1).factorial.factorization p ≤
      q ^ (p * (p ⌈/⌉ (q - p)) - 1).factorial.factorization q := by
  let k := p ⌈/⌉ (q - p)
  have hk : 0 < k := by
    have h := (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt hpq) (b := p) (c := 0)).1
    exact Nat.pos_of_ne_zero fun hz => hp.ne_zero (by simpa using h hz.le)
  have hgap : (k - 1) * (q - p) < p := by
    by_contra! hgap
    have h : k ≤ k - 1 := (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt hpq)).2
      (by simpa only [Nat.mul_comm] using hgap)
    omega
  have hks : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hpk : 0 < p * k := Nat.mul_pos hp.pos hk
  have hstart : (k - 1) * q < p * k := calc
    _ = (k - 1) * p + (k - 1) * (q - p) := by rw [← Nat.mul_add, Nat.add_sub_of_le hpq.le]
    _ < (k - 1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ = p * k := by rw [hks, Nat.mul_comm]
  change p ^ (p * k - 1).factorial.factorization p ≤ q ^ (p * k - 1).factorial.factorization q
  refine (pow_factorization_factorial_le_pow_iff_exists hp hq hpq).2 ⟨k - 1, by omega, ?_⟩
  rw [hks, Nat.mul_comm k p]
  omega

end Nat
