/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Checking nonnegative polynomial differences by two evaluations

For the interval parameter `s ∈ [0, 1)`, the substitution `x = s / (1 - s)` turns a
Bernstein expansion into a polynomial in `x` divided by a power of `1 + x`. The checker
uses the sum of the coefficients and one evaluation at a large natural number. No degree
bound is needed: a short digit expansion merely gives a less powerful test.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

open Polynomial

/-- Add the first `k` digits and the remaining quotient in base `b`. -/
def digitSum (b : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => n % b + digitSum b k (n / b)

/-- Test two polynomial values and the digit sum of their difference. -/
def checkPacked (b k p₁ pB q₁ qB : ℕ) : Bool :=
  q₁ < b && pB ≤ qB && p₁ + digitSum b k (qB - pB) ≤ q₁

private theorem peel (p : ℕ[X]) (b : ℕ) :
    p.eval b = b * p.divX.eval b + p.coeff 0 := by
  calc
    _ = (X * p.divX + C (p.coeff 0)).eval b := by rw [X_mul_divX_add]
    _ = _ := by rw [eval_add, eval_mul, eval_X, eval_C]

private theorem split_eval {b : ℕ} {p : ℕ[X]} (h : p.eval 1 < b) :
    p.eval b % b = p.coeff 0 ∧ p.eval b / b = p.divX.eval b ∧ p.divX.eval 1 < b := by
  rw [peel p 1, one_mul] at h
  have h₀ : p.coeff 0 < b := by omega
  have hb : 0 < b := by omega
  rw [peel p b, add_comm]
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀],
    by rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h₀, zero_add], by omega⟩

private theorem eq_of_packed {b : ℕ} {p q : ℕ[X]} (hp : p.eval 1 < b) (hq : q.eval 1 < b)
    (h : p.eval b = q.eval b) : p = q := by
  ext k
  induction k generalizing p q with
  | zero => rw [← (split_eval hp).1, h, (split_eval hq).1]
  | succ k ih =>
    rw [← coeff_divX, ← coeff_divX]
    apply ih (split_eval hp).2.2 (split_eval hq).2.2
    rw [← (split_eval hp).2.1, h, (split_eval hq).2.1]

private theorem unpack (b k n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ r : ℕ[X], r.eval b = n ∧ r.eval 1 = digitSum b k n ∧
      0 ≤ r.eval₂ (Nat.castRingHom ℝ) x := by
  induction k generalizing n with
  | zero => exact ⟨C n, eval_C, eval_C, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr, hs, hx'⟩ := ih (n / b)
    refine ⟨C (n % b) + X * r, ?_, ?_, ?_⟩
    · rw [eval_add, eval_C, eval_mul, eval_X, hr, Nat.mod_add_div]
    · rw [eval_add, eval_C, eval_mul, eval_X, one_mul, hs, digitSum]
    · rw [eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
      exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hx hx')

-- For natural-coefficient polynomials, passing the digit test gives order on the nonnegative
-- real axis.
theorem eval₂_le_of_checkPacked (p q : ℕ[X]) (b k : ℕ)
    (h : checkPacked b k (p.eval 1) (p.eval b) (q.eval 1) (q.eval b) = true)
    {x : ℝ} (hx : 0 ≤ x) :
    p.eval₂ (Nat.castRingHom ℝ) x ≤ q.eval₂ (Nat.castRingHom ℝ) x := by
  simp only [checkPacked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, hm⟩, hs⟩ := h
  obtain ⟨r, hr, h₁, hr₀⟩ := unpack b k (q.eval b - p.eval b) x hx
  have he : p + r = q := by
    apply eq_of_packed (b := b) _ hq
    · rw [eval_add, hr, Nat.add_sub_of_le hm]
    · rw [eval_add, h₁]
      exact hs.trans_lt hq
  rw [← he, eval₂_add]
  exact le_add_of_nonneg_right hr₀

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
