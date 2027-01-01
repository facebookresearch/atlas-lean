/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Enumerative.BAryBinomialCoefficient
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

namespace MetaMathlibExt

/-! # Symmetry and Pascal recurrence for b-ary binomial coefficients
-/

/-- **Digit-product formula for $b$-ary binomial coefficients.** Let $b \ge 2$ and let $n$, $k$
and $L$ be natural numbers with $n < b^L$ and $k < b^L$. Then the $b$-ary binomial coefficient
$\binom{n}{k}_b$ equals
$$\prod_{i=0}^{L-1} \binom{\lfloor n / b^i \rfloor \bmod b}{\lfloor k / b^i \rfloor \bmod b},$$
the product over the positions $i < L$ of the binomial coefficients of the $i$-th base-$b$ digits
of $n$ and $k$. -/
theorem bAryBinomialCoefficient_eq_prod_div_pow (b n k : ℕ) (hb : 2 ≤ b) {L : ℕ}
    (hn : n < b ^ L) (hk : k < b ^ L) :
    bAryBinomialCoefficient b n k hb =
      ∏ i ∈ Finset.range L, Nat.choose ((n / b ^ i) % b) ((k / b ^ i) % b) := by
  rw [bAryBinomialCoefficient_eq_prod_getD b n k hb ((Nat.digits_length_le_iff (by omega) n).mpr hn)
    ((Nat.digits_length_le_iff (by omega) k).mpr hk)]
  simp only [Nat.getD_digits _ _ hb]

private lemma lt_base_pow (b : ℕ) (hb : 2 ≤ b) (N L : ℕ) (h : N ≤ L) : N < b ^ L :=
  lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_right (by omega) h)

private lemma bary_zero_right (b : ℕ) (hb : 2 ≤ b) (N : ℕ) :
    bAryBinomialCoefficient b N 0 hb = 1 := by
  rw [bAryBinomialCoefficient_eq_prod_div_pow b N 0 hb (lt_base_pow b hb N N le_rfl)
    (lt_base_pow b hb 0 N (Nat.zero_le N))]
  simp [Nat.choose_zero_right]

private lemma bary_split (b : ℕ) (hb : 2 ≤ b) (N K : ℕ) :
    bAryBinomialCoefficient b N K hb
      = Nat.choose (N % b) (K % b) * bAryBinomialCoefficient b (N / b) (K / b) hb := by
  have hNb := Nat.div_le_self N b
  have hKb := Nat.div_le_self K b
  rw [bAryBinomialCoefficient_eq_prod_div_pow b N K hb (lt_base_pow b hb N (N + K + 1) (by omega))
    (lt_base_pow b hb K (N + K + 1) (by omega)),
    bAryBinomialCoefficient_eq_prod_div_pow b (N / b) (K / b) hb
      (lt_base_pow b hb (N / b) (N + K) (by omega)) (lt_base_pow b hb (K / b) (N + K) (by omega)),
    Finset.prod_range_succ', mul_comm]
  simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]

private lemma sub_decomp (b : ℕ) (hb : 0 < b) (N K : ℕ) (hKN : K ≤ N) (hle : K % b ≤ N % b) :
    (N - K) / b = N / b - K / b ∧ (N - K) % b = N % b - K % b := by
  refine (Nat.div_mod_unique hb).mpr ⟨?_, (Nat.sub_le ..).trans_lt (Nat.mod_lt N hb)⟩
  rw [Nat.mul_sub]
  have hmul := Nat.mul_le_mul_left b (Nat.div_le_div_right (c := b) hKN)
  have hN := Nat.mod_add_div N b
  have hK := Nat.mod_add_div K b
  omega

/-- **Symmetry of $b$-ary binomial coefficients.** Let $b \ge 2$ and write $\binom{n}{k}_b$ for
the $b$-ary binomial coefficient. For all natural numbers $k \le n$,
$\binom{n}{k}_b = \binom{n}{n-k}_b$. -/
theorem bAryBinomialCoefficient_symm (b n k : ℕ) (hb : 2 ≤ b) (hkn : k ≤ n) :
    bAryBinomialCoefficient b n k hb = bAryBinomialCoefficient b n (n - k) hb := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.eq_zero_of_le_zero hkn, Nat.sub_zero]
    have hb0 : 0 < b := by omega
    rw [bary_split b hb n k, bary_split b hb n (n - k)]
    by_cases h : k % b ≤ n % b
    · obtain ⟨hq, hr⟩ := sub_decomp b hb0 n k hkn h
      rw [hq, hr, Nat.choose_symm h,
        ih (n / b) (Nat.div_lt_self hn hb) (k / b) (Nat.div_le_div_right hkn)]
    · -- A borrow makes both lowest-digit binomial coefficients vanish.
      have h' : n % b < (n - k) % b := by
        apply lt_of_not_ge
        intro hle
        have heq := (sub_decomp b hb0 n (n - k) (Nat.sub_le ..) hle).2
        rw [Nat.sub_sub_self hkn] at heq
        exact h (heq.trans_le (Nat.sub_le ..))
      rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.choose_eq_zero_of_lt h',
        zero_mul, zero_mul]

private lemma pred_div_mod (b : ℕ) (hb : 2 ≤ b) (N : ℕ) (hN : 0 < N) (h : N % b ≠ 0) :
    (N - 1) / b = N / b ∧ (N - 1) % b = N % b - 1 := by
  have hle : 1 % b ≤ N % b := by rw [Nat.mod_eq_of_lt hb]; exact Nat.pos_of_ne_zero h
  simpa only [Nat.div_eq_of_lt hb, Nat.sub_zero, Nat.mod_eq_of_lt hb] using
    sub_decomp b (by omega) N 1 hN hle

private lemma pred_div_mod_zero (b : ℕ) (hb : 2 ≤ b) (N : ℕ) (hN : 0 < N)
    (h : N % b = 0) :
    (N - 1) / b = N / b - 1 ∧ (N - 1) % b = b - 1 := by
  have hd := Nat.dvd_of_mod_eq_zero h
  have hle := Nat.le_of_dvd hN hd
  refine (Nat.div_mod_unique (by omega : 0 < b)).mpr ⟨?_, by omega⟩
  rw [Nat.mul_sub_one, Nat.mul_div_cancel' hd]
  omega

/-- **Pascal's recurrence for $b$-ary binomial coefficients.** Let $b \ge 2$ and write
$\binom{n}{k}_b$ for the $b$-ary binomial coefficient. For all natural numbers $n$ and $k$ with
$0 < k \le n$ and $\binom{n}{k}_b \ne 0$,
$\binom{n}{k}_b = \binom{n-1}{k-1}_b + \binom{n-1}{k}_b$. -/
theorem bAryBinomialCoefficient_pascal (b n k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hkn : k ≤ n)
    (hne : bAryBinomialCoefficient b n k hb ≠ 0) :
    bAryBinomialCoefficient b n k hb =
      bAryBinomialCoefficient b (n - 1) (k - 1) hb + bAryBinomialCoefficient b (n - 1) k hb := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    have hn := lt_of_lt_of_le hk hkn
    have hb0 : 0 < b := by omega
    rw [bary_split b hb n k] at hne ⊢
    rw [bary_split b hb (n - 1) (k - 1), bary_split b hb (n - 1) k]
    by_cases hmodN : n % b = 0
    · -- Both numbers end in zero, so the recurrence reduces to the quotients.
      have hle := Nat.choose_ne_zero_iff.mp (left_ne_zero_of_mul hne)
      have hmodK := Nat.eq_zero_of_le_zero (hle.trans_eq hmodN)
      obtain ⟨hnq, hnr⟩ := pred_div_mod_zero b hb n hn hmodN
      obtain ⟨hkq, hkr⟩ := pred_div_mod_zero b hb k hk hmodK
      simp only [hnq, hnr, hkq, hkr, hmodN, hmodK, Nat.choose_self, Nat.choose_zero_right, one_mul]
      exact ih (n / b) (Nat.div_lt_self hn hb) (k / b)
        (Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mod_eq_zero hmodK)) hb0)
        (Nat.div_le_div_right hkn) (right_ne_zero_of_mul hne)
    · obtain ⟨hnq, hnr⟩ := pred_div_mod b hb n hn hmodN
      rw [hnq, hnr]
      by_cases hmodK : k % b = 0
      · -- Only k borrows, making the first summand vanish.
        have hlt := Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hmodN) (Nat.mod_lt n hb0)
        rw [(pred_div_mod_zero b hb k hk hmodK).2, Nat.choose_eq_zero_of_lt hlt,
          zero_mul, zero_add, hmodK, Nat.choose_zero_right, Nat.choose_zero_right]
      · -- Neither number borrows: apply Pascal's recurrence to the lowest digits.
        obtain ⟨hkq, hkr⟩ := pred_div_mod b hb k hk hmodK
        rw [hkq, hkr, Nat.choose_eq_choose_pred_add (Nat.pos_of_ne_zero hmodN)
          (Nat.pos_of_ne_zero hmodK), add_mul]

private lemma bary_prod_eq (b : ℕ) (hb : 2 ≤ b) (M J : ℕ) :
    ∏ i ∈ Finset.range (M + J + 1), Nat.choose ((M / b ^ i) % b) ((J / b ^ i) % b)
      = bAryBinomialCoefficient b M J hb :=
  (bAryBinomialCoefficient_eq_prod_div_pow b M J hb (lt_base_pow b hb M _ (by omega))
    (lt_base_pow b hb J _ (by omega))).symm

/--
**Symmetry and Pascal's recurrence for $b$-ary binomial coefficients.** Let $b \ge 2$. For a
natural number $m$ write $m_i = \lfloor m / b^i \rfloor \bmod b$ for its $i$-th base-$b$ digit.
For integers $m$ and $j$, let $C_b(m, j) = \prod_{i=0}^{m+j} \binom{m_i}{j_i}$ if $m \ge 0$ and
$j \ge 0$, and $C_b(m, j) = 0$ otherwise. Then for all integers $n$ and $k$ with $0 < n$ and
$0 \le k \le n$, we have $C_b(n, k) = C_b(n, n - k)$, and if $C_b(n, k) \ne 0$ then
$C_b(n, k) = C_b(n - 1, k - 1) + C_b(n - 1, k)$.

Proves `Wanted` entry `baryBinomial_symmetry_and_pascal`.

Source: Lin Jiu and Christophe Vignat, "On Binomial Identities in Arbitrary
Bases," Journal of Integer Sequences 19 (2016), Article 16.5.5, Theorem
(Symmetry and recurrence), equation (label `eq:recurrence`), lines 432–445,
https://cs.uwaterloo.ca/journals/JIS/VOL19/Jiu/jiu4.tex
-/
theorem baryBinomial_symmetry_and_pascal
    (b : ℕ) (hb : 2 ≤ b) (n k : ℤ) (hn : 0 < n) (hk : 0 ≤ k) (hkn : k ≤ n) :
    let baryBinomial : ℤ → ℤ → ℕ := fun m j =>
      if 0 ≤ m ∧ 0 ≤ j then
        let m' := m.toNat
        let j' := j.toNat
        ∏ i ∈ Finset.range (m' + j' + 1),
          Nat.choose ((m' / b ^ i) % b) ((j' / b ^ i) % b)
      else
        0
    baryBinomial n k = baryBinomial n (n - k) ∧
      (baryBinomial n k ≠ 0 →
        baryBinomial n k =
          baryBinomial (n - 1) (k - 1) + baryBinomial (n - 1) k) := by
  have hn1 : 0 ≤ n - 1 := by omega
  have hkn' := Int.toNat_le_toNat hkn
  have h1 : (0 : ℤ) ≤ 1 := by decide
  simp only [hn.le, hk, sub_nonneg.mpr hkn, hn1, true_and, ite_true, bary_prod_eq b hb,
    Int.toNat_sub'' hn.le hk, Int.toNat_sub'' hn.le h1, Int.toNat_one]
  refine ⟨bAryBinomialCoefficient_symm b _ _ hb hkn', ?_⟩
  intro hne
  rcases hk.eq_or_lt with rfl | hk'
  · simp [bary_zero_right b hb]
  · rw [ite_eq_left (show 0 ≤ k - 1 by omega), Int.toNat_sub'' hk h1, Int.toNat_one]
    exact bAryBinomialCoefficient_pascal b _ _ hb (by omega) hkn' hne

end MetaMathlibExt
