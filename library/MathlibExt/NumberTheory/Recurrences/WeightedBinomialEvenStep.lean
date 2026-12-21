/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.NumberTheory.Recurrences.GibonacciLucasMultiplier
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # First binomial moments of Lucas and Fibonacci numbers -/

namespace MetaMathlibExt

private abbrev F (t : ℤ) : ℝ := Int.fib t

private theorem F_rec (t : ℤ) : F (t + 2) = F (t + 1) + F t := by
  simp only [F, Int.fib_add_two, Int.cast_add, add_comm]

private theorem stride_fold (G : ℤ → ℝ) {k : ℤ} {C : ℝ}
    (shift : ∀ t, G t + G (t + 2 * k) = C * G (t + k)) (n : ℕ) (r : ℤ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * G (r + 2 * k * j) =
      C ^ n * G (r + n * k) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_choose_succ_mul (fun j _ => G (r + 2 * k * j))]
    have h₁ (j : ℤ) : r + 2 * k * (j + 1) = r + 2 * k + 2 * k * j := by ring
    simp only [h₁, ih, pow_succ, Nat.cast_succ]
    rw [show r + 2 * k + n * k = (r + n * k) + 2 * k by ring,
      show r + (n + 1 : ℤ) * k = (r + n * k) + k by ring, ← mul_add, shift, mul_assoc]

private theorem first_moment (G : ℤ → ℝ) {k : ℤ} {C : ℝ}
    (shift : ∀ t, G t + G (t + 2 * k) = C * G (t + k)) (n : ℕ) (r : ℤ) :
    ∑ j ∈ Finset.range (n + 2), (j : ℝ) * ((n + 1).choose j : ℝ) * G (r + 2 * k * j) =
      (n + 1) * C ^ n * G (r + (n + 1 : ℤ) * k + k) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have term (i : ℕ) : ((i + 1 : ℕ) : ℝ) * ((n + 1).choose (i + 1) : ℝ) =
      (n + 1 : ℝ) * (n.choose i : ℝ) := by
    rw [mul_comm]
    exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
  simp only [term, mul_assoc, ← Finset.mul_sum]
  have hx (i : ℤ) : r + 2 * (k * (i + 1)) = r + 2 * k + 2 * k * i := by ring
  simp only [Nat.cast_add, Nat.cast_one, hx, stride_fold G shift]
  rw [show r + 2 * k + n * k = r + (n + 1 : ℤ) * k + k by ring]

private theorem paired (L : ℤ → ℝ) (hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1))
    (s k : ℤ) : 2 * F (s + k) = F s * L k + L s * F k ∧
      2 * L (s + k) = L s * L k + 5 * F s * F k := by
  have fprev (t : ℤ) : F (t - 1) = F (t + 1) - F t := by
    have h := F_rec (t - 1)
    rw [show t - 1 + 2 = t + 1 by ring, sub_add_cancel] at h
    linarith
  have l (t : ℤ) : L t = 2 * F (t + 1) - F t := by
    rw [hL]
    change F (t - 1) + F (t + 1) = 2 * F (t + 1) - F t
    rw [fprev]
    ring
  have ha (x y : ℤ) : F (x + y) = F (x - 1) * F y + F x * F (y + 1) := by
    exact_mod_cast Int.fib_add x y
  constructor
  · rw [ha, fprev, l, l]; ring
  · rw [l, l, l, show s + k + 1 = (s + 1) + k by ring, ha (s + 1) k, ha s k,
      add_sub_cancel_right, fprev]; ring

/-- **Weighted binomial sums of Lucas and Fibonacci numbers with even step.** Let $F_m$ be the
Fibonacci numbers extended to all integers $m$ ($F_0 = 0$, $F_1 = 1$, $F_{m+2} = F_{m+1} + F_m$)
and $L_m = F_{m-1} + F_{m+1}$ the Lucas numbers. For every natural number $n$ and all integers
$k$, $r$ with $k$ even,
$$2 \sum_{j=0}^{n} j \binom{n}{j} L_{r+2kj} = 5 n L_k^{n-1} F_{r+nk} F_k + n L_k^n L_{r+nk}$$
and
$$2 \sum_{j=0}^{n} j \binom{n}{j} F_{r+2kj} = n L_k^{n-1} L_{r+nk} F_k + n L_k^n F_{r+nk}.$$

For $n = 0$ the exponent $n - 1$ is read as $0$; the term carrying it has the factor $n = 0$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 2
(`jis-2024-24.6.2-prop-2`). -/
public theorem lucas_fib_weighted_binomial_sum_even_step
    (L : ℤ → ℝ) (hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1))
    (n : ℕ) (k r : ℤ) (hk : Even k) :
    2 * ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (n.choose j : ℝ) * L (r + 2 * k * j) =
        5 * n * L k ^ (n - 1) * (Int.fib (r + n * k) : ℝ) * (Int.fib k : ℝ) +
          n * L k ^ n * L (r + n * k) ∧
      2 * ∑ j ∈ Finset.range (n + 1),
          (j : ℝ) * (n.choose j : ℝ) * (Int.fib (r + 2 * k * j) : ℝ) =
        n * L k ^ (n - 1) * L (r + n * k) * (Int.fib k : ℝ) +
          n * L k ^ n * (Int.fib (r + n * k) : ℝ) := by
  have lrec (t : ℤ) : L (t + 2) = L (t + 1) + L t := by
    simp only [hL]; change F (t + 2 - 1) + F (t + 2 + 1) = _
    have a := F_rec (t - 1); have b := F_rec (t + 1)
    rw [show t - 1 + 2 = t + 1 by ring, sub_add_cancel] at a
    rw [show t + 1 + 2 = t + 2 + 1 by ring, show t + 1 + 1 = t + 2 by ring] at b
    simp only [show t + 2 - 1 = t + 1 by ring, add_sub_cancel_right,
      show t + 1 + 1 = t + 2 by ring]; linarith
  have shift (G : ℤ → ℝ) (rec : ∀ t, G (t+2) = G (t+1) + G t) (t : ℤ) :
      G t + G (t + 2 * k) = L k * G (t + k) := by
    have h := gibonacci_add_neg_one_pow_mul_eq_lucas_mul L hL G rec k (t + k)
    rw [hk.neg_one_zpow, one_mul, add_sub_cancel_right, show t + k + k = t + 2 * k by ring] at h
    rwa [add_comm]
  cases n with
  | zero => simp
  | succ n =>
    have h := paired L hL (r + ((n + 1 : ℕ) : ℤ) * k) k
    simp only [first_moment L (shift L lrec), first_moment F (shift F F_rec), Nat.add_sub_cancel,
      Nat.cast_succ, pow_succ] at *
    constructor
    · linear_combination ((n : ℝ) + 1) * L k ^ n * h.2
    · linear_combination ((n : ℝ) + 1) * L k ^ n * h.1

end MetaMathlibExt
