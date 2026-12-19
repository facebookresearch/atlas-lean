/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Fib.Basic
import MathlibExt.NumberTheory.Recurrences.GibonacciFibonacciFactorIdentity
import MathlibExt.NumberTheory.Recurrences.GibonacciLucasMultiplier
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# d'Ocagne-type and Lucas-weighted identities for two gibonacci sequences

## References

* Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences
  27 (2024), Article 24.6.2, pp. 1–57, Proposition 23, equation (115) (p. 33),
  Proposition 39 (p. 42), and Proposition 44 (p. 45).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf
-/

namespace MetaMathlibExt

/-- **d'Ocagne-type identity for two gibonacci sequences.** Let $G$ and $H$ be gibonacci
sequences, that is, functions $X : \mathbb{Z} \to \mathbb{R}$ with $X_{j+2} = X_{j+1} + X_j$
for every integer $j$. Then for all integers $r$, $s$, $k$,

$$
H_{r+s} G_{k+1} - H_{r+s+1} G_k =
(-1)^{r-1} (H_{s+1} + H_{s-1}) G_{k-r} + (-1)^r (G_0 H_{k+s-r-1} + G_1 H_{k+s-r}).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 23
(`jis-2024-24.6.2-prop-23`). -/
public theorem gibonacci_dOcagne_type_identity
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (r s k : ℤ) :
    H (r + s) * G (k + 1) - H (r + s + 1) * G k =
      (-1 : ℝ) ^ (r - 1) * (H (s + 1) + H (s - 1)) * G (k - r) +
        (-1 : ℝ) ^ r * (G 0 * H (k + s - r - 1) + G 1 * H (k + s - r)) := by
  -- The two shifted product identities have the same Fibonacci-weighted right side.
  have h₁ := gibonacci_mul_add_neg_one_pow_eq_fib_mul H G hH hG r (k + 1) s
  have h₂ := gibonacci_mul_add_neg_one_pow_eq_fib_mul H G hH hG r k (s + 1)
  have hseed := gibonacci_mul_gibonacci_add_eq_seed_combination G H hG hH (s - 1) (k - r)
  have hsign : (-1 : ℝ) ^ (r - 1) = -(-1 : ℝ) ^ r := by
    simp [zpow_sub_one₀]
  linear_combination (norm := (simp only [hsign]; ring1_nf)) h₁ - h₂ + (-1 : ℝ) ^ r * hseed

/-- **Lucas-weighted identity for two gibonacci sequences.** Let $F_m$ be the Fibonacci numbers
extended to all integers $m$ ($F_0 = 0$, $F_1 = 1$, $F_{m+2} = F_{m+1} + F_m$) and
$L_m = F_{m-1} + F_{m+1}$ the Lucas numbers, and let $G, H \colon \mathbb{Z} \to \mathbb{R}$
satisfy $G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for
all integers $r$, $s$, $t$,
$$L_r (G_0 H_{s+t-1} + G_1 H_{s+t}) - (-1)^r G_{s-r} (H_{t+1} + H_{t-1})
= H_{r+t} (G_{s+1} + G_{s-1}).$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 44
(`jis-2024-24.6.2-prop-44`). -/
public theorem lucas_mul_gibonacci_seed_sub_eq
    (L : ℤ → ℝ) (hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1))
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (r s t : ℤ) :
    L r * (G 0 * H (s + t - 1) + G 1 * H (s + t)) -
        (-1 : ℝ) ^ r * G (s - r) * (H (t + 1) + H (t - 1)) =
      H (r + t) * (G (s + 1) + G (s - 1)) := by
  -- Expand the Lucas multiplier on the two terms of the seed combination.
  have h₀ := gibonacci_add_neg_one_pow_mul_eq_lucas_mul L hL H hH r (s + t - 1)
  have h₁ := gibonacci_add_neg_one_pow_mul_eq_lucas_mul L hL H hH r (s + t)
  have hseed := gibonacci_mul_gibonacci_add_eq_seed_combination G H hG hH (r + t) (s - 1)
  have hdoc := gibonacci_dOcagne_type_identity G H hG hH r t s
  have hsign : (-1 : ℝ) ^ (r - 1) = -(-1 : ℝ) ^ r := by
    simp [zpow_sub_one₀]
  simp only [show s + t - 1 + r = r + t + (s - 1) by omega,
    show s + t - 1 - r = s + t - r - 1 by omega] at h₀
  simp only [show s + t + r = r + t + (s - 1) + 1 by omega] at h₁
  simp only [sub_add_cancel] at hseed
  -- The determinant identity cancels the remaining backward shift terms.
  linear_combination (norm := (simp only [hsign]; ring1_nf))
    -G 0 * h₀ - G 1 * h₁ - hseed - hdoc

end MetaMathlibExt
