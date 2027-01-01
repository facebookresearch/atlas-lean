/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat

@[expose] public section

namespace MetaMathlibExt

private lemma klamkin_R_rec (a : ℚ) (m b : ℕ) (hb : b ≤ m) :
    a / (↑(m + 2) * (m + 1).choose b) + a / (↑(m + 2) * (m + 1).choose (b + 1)) =
      a / (↑(m + 1) * m.choose b) := by
  have hl : ((m + 1 - b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hm : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  calc
    _ = (a * ↑(m + 1 - b) + a * ↑(b + 1)) / (↑(m + 2) * ↑((m + 1) * m.choose b)) := by
      rw [add_div]
      congr 1
      · rw [Nat.mul_comm _ (m.choose b), Nat.choose_mul_succ_eq, Nat.cast_mul,
          ← mul_assoc, mul_div_mul_right _ _ hl]
      · rw [Nat.add_one_mul_choose_eq, Nat.cast_mul, ← mul_assoc, mul_div_mul_right _ _ hr]
    _ = _ := by
      rw [← mul_add, ← Nat.cast_add, show m + 1 - b + (b + 1) = m + 2 by omega,
        mul_comm a, mul_div_mul_left _ _ hm, Nat.cast_mul]

/--
**Klamkin's binomial reciprocal identity.** For natural numbers $n$, $b$ and $x$ with
$n + b \le x$, the following equality of rational numbers holds:

$$\sum_{k=0}^{n} \frac{\binom{n}{k}}{\binom{x}{k+b}} = \frac{x+1}{(x-n+1)\binom{x-n}{b}}.$$

Proves `Wanted` entry `klamkin_binomial_reciprocal_identity`.

Source: H. W. Gould and Jocelyn Quaintance, "On the Binomial Identities of Frisch and
Klamkin," Journal of Integer Sequences 19 (2016), Article 16.7.7, Eq. `klam1a`,
lines 105–107, <https://cs.uwaterloo.ca/journals/JIS/VOL19/Gould/gould8.tex>.
-/
theorem klamkin_binomial_reciprocal_identity
    (n b x : ℕ) (h : n + b ≤ x) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) / (Nat.choose x (k + b) : ℚ) =
      ((x + 1 : ℕ) : ℚ) /
        (((x - n + 1 : ℕ) : ℚ) * (Nat.choose (x - n) b : ℚ)) := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_zero, Finset.sum_range_one, Nat.choose_zero_right,
      Nat.cast_one, one_div]
    rw [div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero x))]
  | succ n ih =>
    have hs := Finset.sum_choose_succ_mul (fun i _ => (Nat.choose x (i + b) : ℚ)⁻¹) n
    simp only [← div_eq_mul_inv, Nat.add_assoc, Nat.add_comm 1 b] at hs
    rw [hs, ih b (by omega), ih (b + 1) (by omega), show x - n = x - (n + 1) + 1 by omega]
    exact klamkin_R_rec _ _ _ (by omega)

end MetaMathlibExt
