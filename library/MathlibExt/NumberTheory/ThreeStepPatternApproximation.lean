/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AlternatingSeriesContinuedFraction

/-!
# Rational approximations for the three-step continued fraction

For a natural number $\beta$ and positive integer coefficients $\omega_n$, the three-step
alternating series has a reduced rational approximant of denominator $q_{3n}$ for every $n \ge 1$.
The error is nonzero and at most $2^\beta/(\omega_n q_{3n}^{2+\beta})$.

## References

* Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with Predictable
  Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025), Article 25.1.4,
  pp. 1–11, Proposition 8, equations (3) and (11), and the denominator comparison in Theorem 9.
  The paper assumes $\beta \ge 1$; the approximation bound also holds for $\beta = 0$.
* The continued fraction expansion is `MetaMathlibExt.threeStepPattern_alternatingSeries_contFract`
  in `MathlibExt.NumberTheory.AlternatingSeriesContinuedFraction`.
-/

namespace MetaMathlibExt

open GenContFract

/-- **Reduced rational approximations of the three-step pattern.** Let $\beta$ be a natural
number, let $(\omega_n)_{n \ge 0}$ be positive integers, and let $q_n$ be the corresponding
three-step denominators. For every $n \ge 1$, there is a rational with reduced denominator
$q_{3n} \ge 3n$ that approximates $x = \sum_i (-1)^i/(q_i q_{i+1})$ with nonzero error at most
$2^\beta/(\omega_n q_{3n}^{2+\beta})$. The proof uses the $3n$th convergent as the witness. -/
public theorem threeStepPattern_exists_rat_approximation (β : ℕ) (ω : ℕ → ℕ)
    (hω : ∀ n, 0 < ω n) (n : ℕ) (hn : 1 ≤ n) :
    let q := threeStepPatternDen β ω
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    ∃ r : ℚ, r.den = q (3 * n) ∧ 3 * n ≤ r.den ∧
      0 < |x - (r : ℝ)| ∧
      |x - (r : ℝ)| ≤ (2 : ℝ) ^ β / ((ω n : ℝ) * (r.den : ℝ) ^ (2 + β)) := by
  intro q x
  obtain ⟨-, hhead, hfirst, hblocks⟩ := threeStepPattern_alternatingSeries_contFract β ω hω
  let a : ℕ → ℕ
    | 0 => ω 0
    | j + 1 => if j % 3 = 2 then ω (j / 3 + 1) * q j ^ β else 1
  have hrec (j : ℕ) : q (j + 2) = a (j + 1) * q (j + 1) + q j := by
    dsimp only [q, a]
    rw [threeStepPatternDen]
    split <;> simp_all only [one_mul, mul_right_comm]
  have hdigit (j : ℕ) : (GenContFract.of x).partDens.get? j = some (a j : ℝ) := by
    cases j with
    | zero => exact hfirst
    | succ j =>
      have hj : j = 3 * (j / 3) + j % 3 := by omega
      rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h | h | h
      · have hs : j + 1 = 3 * (j / 3) + 1 := by omega
        simpa [a, h, hs] using (hblocks (j / 3)).1
      · have hs : j + 1 = 3 * (j / 3) + 2 := by omega
        simpa [a, h, hs] using (hblocks (j / 3)).2.1
      · have hs : j + 1 = 3 * (j / 3) + 3 := by omega
        have hs' : j = 3 * (j / 3) + 2 := by omega
        simpa [a, h, hs, Nat.cast_mul, Nat.cast_pow, ← hs'] using (hblocks (j / 3)).2.2
  change (GenContFract.of x).h = 0 at hhead
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  have ha : a (3 * k + 1 + 1) = 1 := by
    change (if (3 * k + 1) % 3 = 2 then ω ((3 * k + 1) / 3 + 1) * q (3 * k + 1) ^ β else 1) = 1
    rw [ite_eq_right (by omega)]
  have hnext : a (3 * k + 1 + 1 + 1) = ω (k + 1) * q (3 * k + 1 + 1) ^ β := by
    change (if (3 * k + 1 + 1) % 3 = 2 then ω ((3 * k + 1 + 1) / 3 + 1) * q (3 * k + 1 + 1) ^ β
      else 1) = _
    rw [ite_eq_left (by omega), show (3 * k + 1 + 1) / 3 + 1 = k + 1 by omega]
  rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring]
  exact exists_rat_den_eq_abs_sub_le_two_pow_of_partDens hhead hdigit rfl rfl hrec (by omega) ha
    (hω (k + 1)) hnext

end MetaMathlibExt
