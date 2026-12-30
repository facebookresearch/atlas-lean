/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-! # Bell Number Convolution Identity -/

private lemma bell_range (j : ℕ) :
    (Nat.bell (j + 1) : ℤ) =
      ∑ t ∈ Finset.range (j + 1), ((Nat.choose j t : ℕ) : ℤ) * (Nat.bell t : ℤ) := by
  rw [← Finset.sum_range_reflect, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.choose_symm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

-- Recurrence for the inner Stirling-weighted sum, from `stirlingFirst_succ_succ`.
private lemma inner_rec (n p : ℕ) :
    ∑ m ∈ Finset.range (p + 1 + 1),
        ((Nat.bell (n + m) : ℤ) * ((-1 : ℤ) ^ (p + 1 - m) * (Nat.stirlingFirst (p + 1) m : ℤ)))
    = (∑ m ∈ Finset.range (p + 1),
        ((Nat.bell (n + 1 + m) : ℤ) * ((-1 : ℤ) ^ (p - m) * (Nat.stirlingFirst p m : ℤ))))
      - (p : ℤ) * (∑ m ∈ Finset.range (p + 1),
        ((Nat.bell (n + m) : ℤ) * ((-1 : ℤ) ^ (p - m) * (Nat.stirlingFirst p m : ℤ)))) := by
  -- Shift the subtracted sum by one. The factor `p` kills the lower endpoint even for `p = 0`.
  let f (m : ℕ) := (p : ℤ) * ((Nat.bell (n + m) : ℤ) *
    ((-1 : ℤ) ^ (p - m) * (Nat.stirlingFirst p m : ℤ)))
  have shift : (∑ m ∈ Finset.range (p + 1), f m) =
      ∑ m ∈ Finset.range (p + 1), f (m + 1) := by
    have h₀ : f 0 = 0 := by cases p <;> simp [f]
    have htop : f (p + 1) = 0 := by
      simp [f, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self p)]
    rw [Finset.sum_range_succ' f p, Finset.sum_range_succ (fun m => f (m + 1)) p, h₀, htop]
  rw [Finset.sum_range_succ' _ (p + 1), Nat.stirlingFirst_succ_zero, Nat.cast_zero, mul_zero,
    mul_zero, add_zero, Finset.mul_sum, shift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  dsimp only [f]
  rw [Nat.stirlingFirst_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.add_right_comm n 1 m,
    Nat.add_assoc n m 1]
  push_cast
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) with h | rfl
  · rw [show p - m = p - (m + 1) + 1 by omega, pow_succ]
    ring
  · simp [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self _)]

-- Binomial inversion kernel: choose_mul + binomial theorem.
private lemma choose_pow_mul (n t : ℕ) (a b : ℤ) (ht : t ≤ n) :
    (∑ k ∈ Finset.Ico t (n + 1),
      (((Nat.choose n k : ℕ) : ℤ) * a ^ (n - k) * (((Nat.choose k t : ℕ) : ℤ) * b ^ (k - t))))
    = ((Nat.choose n t : ℕ) : ℤ) * (a + b) ^ (n - t) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.succ_sub ht, add_comm a b, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, ← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right t i), Nat.cast_mul,
    Nat.add_sub_cancel_left, ← Nat.sub_sub]
  ac_rfl

/-- For integers `a`, `b` and any `f : ℕ → ℤ`, the iterated binomial sum
$\sum_{k=0}^{n} \binom{n}{k} a^{n-k} \sum_{t=0}^{k} \binom{k}{t} b^{k-t} f(t)$ equals
$\sum_{t=0}^{n} \binom{n}{t} (a+b)^{n-t} f(t)$. -/
private lemma choose_pow_mul_sum (n : ℕ) (a b : ℤ) (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose n k : ℕ) : ℤ) * a ^ (n - k) *
      ∑ t ∈ Finset.range (k + 1), ((Nat.choose k t : ℕ) : ℤ) * b ^ (k - t) * f t)
    = ∑ t ∈ Finset.range (n + 1), ((Nat.choose n t : ℕ) : ℤ) * (a + b) ^ (n - t) * f t := by
  simp only [Finset.mul_sum, ← Nat.Ico_zero_eq_range]
  rw [← Finset.sum_Ico_Ico_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← choose_pow_mul n t a b (Nat.le_of_lt_succ (Finset.mem_Ico.mp ht).2), Finset.sum_mul]
  simp only [mul_assoc]

-- Expand the Bell recurrence inside the outer sum and swap summation order.
private lemma outer_expand (n p : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (((Nat.choose n k : ℕ) : ℤ) * ((p : ℤ) + 1) ^ (n - k) * (Nat.bell k : ℤ)))
    = ∑ j ∈ Finset.range (n + 1),
      (((Nat.choose n j : ℕ) : ℤ) * (p : ℤ) ^ (n - j) * (Nat.bell (j + 1) : ℤ)) := by
  have h := choose_pow_mul_sum n (p : ℤ) 1 (fun t => (Nat.bell t : ℤ))
  simp only [one_pow, mul_one] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [bell_range j]

-- Split the outer sum by Pascal's rule and factor out one power of `p`.
private lemma outer_shift (n p : ℕ) :
    (∑ k ∈ Finset.range (n + 1 + 1),
      (((Nat.choose (n + 1) k : ℕ) : ℤ) * (p : ℤ) ^ (n + 1 - k) * (Nat.bell k : ℤ)))
    = (p : ℤ) * (∑ k ∈ Finset.range (n + 1),
        (((Nat.choose n k : ℕ) : ℤ) * (p : ℤ) ^ (n - k) * (Nat.bell k : ℤ)))
      + ∑ j ∈ Finset.range (n + 1),
        (((Nat.choose n j : ℕ) : ℤ) * (p : ℤ) ^ (n - j) * (Nat.bell (j + 1) : ℤ)) := by
  simp only [mul_assoc]
  rw [Finset.sum_choose_succ_mul (fun i j => (p : ℤ) ^ j * i.bell) n, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), pow_succ]
  ac_rfl

-- Recurrence for the outer Bell-weighted sum.
private lemma outer_rec (n p : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (((Nat.choose n k : ℕ) : ℤ) * ((p : ℤ) + 1) ^ (n - k) * (Nat.bell k : ℤ)))
    = (∑ k ∈ Finset.range (n + 1 + 1),
        (((Nat.choose (n + 1) k : ℕ) : ℤ) * (p : ℤ) ^ (n + 1 - k) * (Nat.bell k : ℤ)))
      - (p : ℤ) * (∑ k ∈ Finset.range (n + 1),
        (((Nat.choose n k : ℕ) : ℤ) * (p : ℤ) ^ (n - k) * (Nat.bell k : ℤ))) := by
  rw [outer_expand n p, outer_shift n p]
  ring

/-- For any `f : ℕ → ℤ`, $\sum_{t=0}^{n} \binom{n}{t} 0^{n-t} f(t) = f(n)$
(with $0^0 = 1$). -/
private lemma choose_zero_pow_sum (n : ℕ) (f : ℕ → ℤ) :
    (∑ t ∈ Finset.range (n + 1), ((Nat.choose n t : ℕ) : ℤ) * (0 : ℤ) ^ (n - t) * f t) = f n := by
  refine (Finset.sum_eq_single n ?_ ?_).trans (by simp)
  · intro t ht htn
    have htn2 : t < n := by
      have hmem := Finset.mem_range.mp ht
      omega
    have hne : n - t ≠ 0 := by omega
    rw [zero_pow hne]
    simp
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

-- The inner Stirling-weighted sum equals the Bell-weighted power sum.
private lemma key (n p : ℕ) :
    (∑ m ∈ Finset.range (p + 1),
      ((Nat.bell (n + m) : ℤ) * ((-1 : ℤ) ^ (p - m) * (Nat.stirlingFirst p m : ℤ))))
    = ∑ k ∈ Finset.range (n + 1),
      (((Nat.choose n k : ℕ) : ℤ) * (p : ℤ) ^ (n - k) * (Nat.bell k : ℤ)) := by
  induction p generalizing n with
  | zero =>
    have h1 : (∑ m ∈ Finset.range (0 + 1),
        ((Nat.bell (n + m) : ℤ) * ((-1 : ℤ) ^ (0 - m) * (Nat.stirlingFirst 0 m : ℤ))))
        = (Nat.bell n : ℤ) := by
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
      simp [Nat.stirlingFirst_zero]
    exact h1.trans (choose_zero_pow_sum n (fun k => (Nat.bell k : ℤ))).symm
  | succ p ih =>
    rw [inner_rec n p, Nat.cast_add, Nat.cast_one, outer_rec n p, ih (n + 1), ih n]

/--
**Gould–Quaintance double-sum formula for Bell numbers.** Write $B_n$ for the $n$-th Bell
number and $s(p, m) = (-1)^{p-m} {p \brack m}$ for the signed Stirling number of the first kind,
where ${p \brack m}$ is the number of permutations of $p$ elements with exactly $m$ cycles. For all
natural numbers $n$ and $p$, with the convention $0^0 = 1$,
$$B_n = \sum_{k=0}^{n} (-p)^{n-k} \binom{n}{k} \sum_{m=0}^{p} B_{k+m}\, s(p, m).$$

The source states the formula for $p \ge 1$; with $0^0 = 1$ it also holds for $p = 0$.

Proves `Wanted` entry `bell_eq_signed_stirlingFirst_convolution`.

Source: H. W. Gould and Jocelyn Quaintance, "Implications of Spivey's Bell
Number Formula," Journal of Integer Sequences 11 (2008), Article 08.3.7,
Theorem, equation (E:4), lines 177–182,
https://cs.uwaterloo.ca/journals/JIS/VOL11/Gould/gould35.tex
-/
theorem bell_eq_signed_stirlingFirst_convolution
    (n p : ℕ) :
    (Nat.bell n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-(p : ℤ)) ^ (n - k) * (Nat.choose n k : ℤ) *
          (∑ m ∈ Finset.range (p + 1),
            (Nat.bell (k + m) : ℤ) * ((-1 : ℤ) ^ (p - m) * (Nat.stirlingFirst p m : ℤ))) := by
  calc (Nat.bell n : ℤ)
      = ∑ k ∈ Finset.range (n + 1), ((Nat.choose n k : ℕ) : ℤ) * (-(p : ℤ)) ^ (n - k) *
          ∑ t ∈ Finset.range (k + 1), ((Nat.choose k t : ℕ) : ℤ) * (p : ℤ) ^ (k - t) *
            (Nat.bell t : ℤ) := by
        rw [choose_pow_mul_sum n (-(p : ℤ)) (p : ℤ) (fun t => (Nat.bell t : ℤ)), neg_add_cancel,
          choose_zero_pow_sum n (fun t => (Nat.bell t : ℤ))]
    _ = ∑ k ∈ Finset.range (n + 1),
        (-(p : ℤ)) ^ (n - k) * (Nat.choose n k : ℤ) *
          (∑ m ∈ Finset.range (p + 1),
            (Nat.bell (k + m) : ℤ) * ((-1 : ℤ) ^ (p - m) * (Nat.stirlingFirst p m : ℤ))) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [key k p]
        ring

end MetaMathlibExt
