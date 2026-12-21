/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import MathlibExt.NumberTheory.AlternatingSeriesContinuedFraction
import MathlibExt.NumberTheory.IrrationalityExponentOfRatApproximation

/-!
# Irrationality exponent of the two-step continued fraction

If $\beta \ge 1$ and all the $\omega_n$ are positive integers, the two-step alternating
series has irrationality exponent at least $2 + \beta + L$, where $L$ is the extended-real
limit superior of $\log(\omega_n)/\log(q_{2n})$. Its sum is transcendental.

## References

* Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with Predictable
  Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025), Article 25.1.4,
  pp. 1–11, Theorem 3. We use the convergent error bound directly instead of the formula for
  the irrationality exponent cited in the paper.
* K. F. Roth, *Rational approximation to algebraic numbers*, Mathematika 2 (1955), pp. 1–20
  (Theorem 1 of Ayadi–Ben Bechir–Saadaoui).
-/

namespace MetaMathlibExt

open Filter
open GenContFract

/-- Reduced rational approximations of the two-step pattern, from its convergents. -/
private theorem twoStepPattern_exists_rat_approximation (β : ℕ) (ω : ℕ → ℕ)
    (hω : ∀ n, 0 < ω n) (n : ℕ) (hn : 1 ≤ n) :
    let q := twoStepPatternDen β ω
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    ∃ r : ℚ, r.den = q (2 * n) ∧ 2 * n ≤ r.den ∧
      0 < |x - (r : ℝ)| ∧
      |x - (r : ℝ)| ≤ (2 : ℝ) ^ β / ((ω n : ℝ) * (r.den : ℝ) ^ (2 + β)) := by
  intro q x
  obtain ⟨-, hhead, hfirst, hblocks⟩ := twoStepPattern_alternatingSeries_contFract β ω hω
  let a : ℕ → ℕ
    | 0 => ω 0
    | j + 1 => if j % 2 = 0 then 1 else ω (j / 2 + 1) * q j ^ β
  have hrec (j : ℕ) : q (j + 2) = a (j + 1) * q (j + 1) + q j := by
    dsimp only [q, a]
    rw [twoStepPatternDen]
    split <;> simp_all only [one_mul]
  have hdigit (j : ℕ) : (GenContFract.of x).partDens.get? j = some (a j : ℝ) := by
    cases j with
    | zero => exact hfirst
    | succ j =>
      rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h | h
      · have hs : j + 1 = 2 * (j / 2) + 1 := by omega
        simpa [a, h, hs] using (hblocks (j / 2)).1
      · have hs : j + 1 = 2 * (j / 2) + 2 := by omega
        have hs' : j = 2 * (j / 2) + 1 := by omega
        simpa [a, h, hs, Nat.cast_mul, Nat.cast_pow, ← hs'] using (hblocks (j / 2)).2
  change (GenContFract.of x).h = 0 at hhead
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  have ha : a (2 * k + 1) = 1 := by
    change (if 2 * k % 2 = 0 then 1 else ω (2 * k / 2 + 1) * q (2 * k) ^ β) = 1
    rw [ite_eq_left (by omega)]
  have hnext : a (2 * k + 1 + 1) = ω (k + 1) * q (2 * k + 1) ^ β := by
    change (if (2 * k + 1) % 2 = 0 then 1 else ω ((2 * k + 1) / 2 + 1) * q (2 * k + 1) ^ β) = _
    rw [ite_eq_right (by omega), show (2 * k + 1) / 2 + 1 = k + 1 by omega]
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  exact exists_rat_den_eq_abs_sub_le_two_pow_of_partDens hhead hdigit rfl rfl hrec (by omega) ha
    (hω (k + 1)) hnext

/-- **Irrationality exponent of the two-step pattern.** Let $\beta \ge 1$ be a natural number,
let $(\omega_n)_{n \ge 0}$ be positive integers, let $(q_n)_{n \ge 0}$ be the convergent
denominators of the two-step pattern for $\beta$ and $(\omega_n)$, and let
$x = \sum_{i \ge 0} (-1)^i / (q_i q_{i+1})$. Let $L$ be the limit superior, in the extended real
numbers, of $\ln \omega_n / \ln q_{2n}$ as $n \to \infty$. Then $x$ is Liouville with exponent $p$
for every real $p < 2 + \beta + L$, that is, for each such $p$ there is a constant $C$ such that
$0 < |x - m/k| < C / k^p$ for infinitely many positive integers $k$, each with some integer $m$.
Moreover $2 + \beta \le 2 + \beta + L$, and $x$ is transcendental.

In other words, the irrationality exponent of $x$ satisfies $\mu(x) \ge 2 + \beta + L$, where $L$
may be $+\infty$.

Source: Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with
Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Theorem 3. -/
public theorem twoStepPattern_irrationalityExponent (β : ℕ) (hβ : 1 ≤ β) (ω : ℕ → ℕ)
    (hω : ∀ n, 0 < ω n) :
    let q := twoStepPatternDen β ω
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    let L : EReal := Filter.limsup (fun n : ℕ =>
      ((Real.log (ω n) / Real.log (q (2 * n)) : ℝ) : EReal)) Filter.atTop
    (∀ p : ℝ, (p : EReal) < 2 + β + L → LiouvilleWith p x) ∧
      (2 + β : EReal) ≤ 2 + β + L ∧ Transcendental ℤ x := by
  intro q x L
  exact irrationalityExponent_of_exists_rat_approximation β hβ 2 le_rfl ω q hω x
    (twoStepPattern_exists_rat_approximation β ω hω)

end MetaMathlibExt
