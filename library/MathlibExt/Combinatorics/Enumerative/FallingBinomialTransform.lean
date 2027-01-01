/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MultipleBinomialTransform
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

private theorem falling_comp (j l : ℤ) (a : ℕ → ℤ) (n : ℕ) :
    fallingKBinomialTransform j (fallingKBinomialTransform l a) n =
      fallingKBinomialTransform (j + l) a n := by
  simp only [fallingKBinomialTransform, Finset.mul_sum, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_Ico_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2
  -- Shift the intermediate index to i + t to match the expansion of (l + j)^(n - i).
  rw [Finset.sum_Ico_eq_sum_range, Nat.succ_sub hin, add_comm j l, add_pow,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Nat.add_sub_cancel_left, ← Nat.sub_sub, ← mul_assoc _ _ (a i), mul_mul_mul_comm,
    ← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right i t), Nat.add_sub_cancel_left, Nat.cast_mul]
  ac_rfl

private theorem falling_zero (a : ℕ → ℤ) :
    fallingKBinomialTransform 0 a = a := by
  funext n
  simp only [fallingKBinomialTransform]
  have hmain : (∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℤ) * (0 : ℤ) ^ (n - i) * a i) =
      (Nat.choose n n : ℤ) * (0 : ℤ) ^ (n - n) * a n := by
    have h1 : ∀ b ∈ Finset.range (n + 1), b ≠ n →
        (Nat.choose n b : ℤ) * (0 : ℤ) ^ (n - b) * a b = 0 := by
      intro b hb hne
      have hb1 : b < n + 1 := Finset.mem_range.mp hb
      have hlt : b < n := by omega
      have hz : (0 : ℤ) ^ (n - b) = 0 := zero_pow (by omega)
      simp [hz]
    have h2 : n ∉ Finset.range (n + 1) →
        (Nat.choose n n : ℤ) * (0 : ℤ) ^ (n - n) * a n = 0 := by
      intro hcon
      exact absurd (Finset.mem_range.mpr (by omega : n < n + 1)) hcon
    exact Finset.sum_eq_single n h1 h2
  rw [hmain]
  simp

private theorem multiple_eq_falling (m : ℕ) (a : ℕ → ℤ) :
    multipleBinomialTransform m a = fallingKBinomialTransform (m : ℤ) a := by
  induction m with
  | zero =>
    simp only [multipleBinomialTransform, Nat.cast_zero]
    exact (falling_zero a).symm
  | succ m ih =>
    funext n
    simp only [multipleBinomialTransform, binomialTransform]
    rw [ih]
    have e3 := falling_comp 1 (m : ℤ) a n
    have ecast : ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) := by push_cast; ring
    rw [ecast]
    exact e3

private theorem iterate_neg_eq_falling (m : ℕ) (a : ℕ → ℤ) :
    Nat.iterate (fallingKBinomialTransform (-1)) m a =
      fallingKBinomialTransform (-(m : ℤ)) a := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, neg_zero]
    show a = fallingKBinomialTransform 0 a
    exact (falling_zero a).symm
  | succ m ih =>
    funext n
    rw [Function.iterate_succ_apply']
    rw [ih]
    have e3 := falling_comp (-1) (-(m : ℤ)) a n
    have ecast : (-((m + 1 : ℕ) : ℤ)) = (-1) + (-(m : ℤ)) := by push_cast; ring
    rw [ecast]
    exact e3

/--
**The k-fold binomial transform is the falling k-binomial transform.** For every integer
sequence $a$ and every integer $k$: if $k \ge 0$, applying the binomial transform $k$ times to
$a$ gives the falling $k$-binomial transform of $a$; if $k < 0$, applying the inverse binomial
transform (the falling $(-1)$-binomial transform) $-k$ times to $a$ gives the falling
$k$-binomial transform of $a$. In both cases the equality is one of integer sequences.

Source: Michael Z. Spivey and Laura L. Steil, "The k-Binomial Transforms and
the Hankel Transform", Journal of Integer Sequences 9 (2006), Article 06.1.1, Theorem
`falling_equiv`, lines 636-640,
<https://cs.uwaterloo.ca/journals/JIS/VOL9/Spivey/spivey7.tex>.

Proves `Wanted` entry `falling_equiv`.
-/
theorem falling_equiv
    (a : ℕ → ℤ) (k : ℤ) :
    (if 0 ≤ k then multipleBinomialTransform k.toNat a
      else Nat.iterate (fallingKBinomialTransform (-1)) (-k).toNat a) =
      fallingKBinomialTransform k a := by
  by_cases h : 0 ≤ k
  · simp only [h, ite_true]
    have e := multiple_eq_falling k.toNat a
    have hk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg h
    rw [hk] at e
    exact e
  · simp only [h, ite_false]
    have e := iterate_neg_eq_falling (-k).toNat a
    have hk : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    rw [hk] at e
    have hk2 : (- -k) = k := neg_neg k
    rw [hk2] at e
    exact e

end MetaMathlibExt
