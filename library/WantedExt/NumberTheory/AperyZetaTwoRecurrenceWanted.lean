/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.AperyZetaTwoSequences
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Apéry's recurrence, Casoratian and denominators for `ζ(2)`

A statement-only request about Apéry's sequences for `ζ(2)`: the three-term recurrence that both
sequences satisfy, their Casoratian, the convergence of the ratios to `ζ(2)` and the denominator
bound.

The sequences are the two components of `MetaMathlibExt.aperyZetaTwoSequences`, the denominators
cast from `ℕ+` to `ℚ`; `lcm {1, …, n}` is Mathlib's `Nat.lcmUpto n`, which is `1` at `n = 0`;
`ζ(2)` is the real part of Mathlib's `riemannZeta 2`. The example at the end evaluates the first
terms and checks the recurrence at `n = 1`, the Casoratian at `n = 0` and `n = 1`, and the
denominator bound at `n = 2`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Recurrence, Casoratian, limit and denominators of Apéry's sequences for $\zeta(2)$.**
For every natural number $n$, let

$$b_n^{(2)} = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}$$

and

$$a_n^{(2)} = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}
\left(2\sum_{m=1}^{n}\frac{(-1)^{m-1}}{m^2} +
\sum_{m=1}^{k}\frac{(-1)^{n+m-1}}{m^2\binom{n}{m}\binom{n+m}{m}}\right)$$

be Apéry's denominator and numerator sequences for $\zeta(2)$, where empty sums vanish; the
$b_n^{(2)}$ are positive integers and the $a_n^{(2)}$ are rational numbers. For a natural number
$n$, let $d_n = \operatorname{lcm}\{1, \dots, n\}$, with $d_0 = 1$. Then:

- for every integer $n \ge 1$, both $u_n = b_n^{(2)}$ and $u_n = a_n^{(2)}$ satisfy
  $(n + 1)^2 u_{n+1} - (11 n^2 + 11 n + 3) u_n - n^2 u_{n-1} = 0$;
- for every natural number $n$,
  $b_n^{(2)} a_{n+1}^{(2)} - b_{n+1}^{(2)} a_n^{(2)} = 5 (-1)^n / (n + 1)^2$;
- the ratios $a_n^{(2)} / b_n^{(2)}$ converge, as $n \to \infty$, to the real part
  $\operatorname{Re} \zeta(2)$ of the value at $2$ of the Riemann zeta function $\zeta$;
- for every natural number $n$, the number $d_n^2 a_n^{(2)}$ is an integer.

Source: [A. B. Mingarelli, *Principal Solutions of Recurrence Relations and Irrationality Questions
in Number Theory* (§4, Example 2, (42) and (43), pp. 16–17; §2, the Wronskian identity (5), p. 3,
for the self-adjoint form of the recurrence given in Example 2)][mingarelli2023principal] for the
recurrence, the limit and the Casoratian identity; [W. Zudilin, *An Apéry-like difference equation
for Catalan's constant* (§1, (1), pp. 1–2)][zudilin2002catalan] for the denominator bound. -/
theorem_wanted aperyZetaTwoSequences_recurrence_casoratian_limit_denominators :
    let b : ℕ → ℚ := fun n => (((aperyZetaTwoSequences.1.1 n : ℕ+) : ℕ) : ℚ)
    let a : ℕ → ℚ := aperyZetaTwoSequences.1.2
    (∀ n : ℕ, 1 ≤ n →
      ((n : ℚ) + 1) ^ 2 * b (n + 1) - (11 * (n : ℚ) ^ 2 + 11 * n + 3) * b n -
          (n : ℚ) ^ 2 * b (n - 1) = 0 ∧
        ((n : ℚ) + 1) ^ 2 * a (n + 1) - (11 * (n : ℚ) ^ 2 + 11 * n + 3) * a n -
          (n : ℚ) ^ 2 * a (n - 1) = 0) ∧
    (∀ n : ℕ, b n * a (n + 1) - b (n + 1) * a n = 5 * (-1) ^ n / ((n : ℚ) + 1) ^ 2) ∧
    Filter.Tendsto (fun n : ℕ => ((a n / b n : ℚ) : ℝ)) Filter.atTop
      (nhds (riemannZeta 2).re) ∧
    ∀ n : ℕ, ∃ z : ℤ, ((Nat.lcmUpto n : ℕ) : ℚ) ^ 2 * a n = z

end

/- The first terms `b₀, b₁, b₂ = 1, 3, 19` and `a₀, a₁, a₂ = 0, 5, 125/4`; the recurrence at
`n = 1`, that is `2² · 19 - (11 + 11 + 3) · 3 - 1² · 1 = 0` and
`2² · 125/4 - (11 + 11 + 3) · 5 - 1² · 0 = 0`; the Casoratian at `n = 0` and `n = 1`; and
`d₂² a₂ = 2² · 125/4 = 125`. -/
example :
    let b : ℕ → ℚ := fun n => (((aperyZetaTwoSequences.1.1 n : ℕ+) : ℕ) : ℚ)
    let a : ℕ → ℚ := aperyZetaTwoSequences.1.2
    (b 0, b 1, b 2) = (1, 3, 19) ∧ (a 0, a 1, a 2) = (0, 5, 125 / 4) ∧
      2 ^ 2 * b 2 - (11 + 11 + 3) * b 1 - 1 ^ 2 * b 0 = 0 ∧
      2 ^ 2 * a 2 - (11 + 11 + 3) * a 1 - 1 ^ 2 * a 0 = 0 ∧
      b 0 * a 1 - b 1 * a 0 = 5 ∧ b 1 * a 2 - b 2 * a 1 = -5 / 4 ∧
      ((Nat.lcmUpto 2 : ℕ) : ℚ) ^ 2 * a 2 = 125 := by
  intro b a
  have hb : ∀ n, b n = (binomialPowerSeq 2 1 n : ℚ) := fun n => by
    simp only [b, (aperyZetaTwoSequences.2 n).1]
  have hb0 : binomialPowerSeq 2 1 0 = 1 := by decide
  have hb1 : binomialPowerSeq 2 1 1 = 3 := by decide
  have hb2 : binomialPowerSeq 2 1 2 = 19 := by decide
  have ha0 : a 0 = 0 := by
    simp [a, (aperyZetaTwoSequences.2 0).2]
  have ha1 : a 1 = 5 := by
    simp only [a, (aperyZetaTwoSequences.2 1).2]
    norm_num [Finset.sum_range_succ]
  have ha2 : a 2 = 125 / 4 := by
    have h42 : Nat.choose 4 2 = 6 := by decide
    simp only [a, (aperyZetaTwoSequences.2 2).2]
    norm_num [Finset.sum_range_succ, Finset.sum_Icc_succ_top, h42]
  have hl : Nat.lcmUpto 2 = 2 := by decide
  simp only [hb, hb0, hb1, hb2, ha0, ha1, ha2, hl]
  norm_num

end MetaMathlibExt
