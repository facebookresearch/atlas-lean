/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FibonacciGeneratingFunctions
import MathlibExt.NumberTheory.KnappSmallPositive
import Mathlib.Tactic.Linarith

/-!
# A small Knapp value on a two-sided Fibonacci orbit when $a^2 + ab - b^2 < 0$

For integers $a, b$ with $a^2 + ab - b^2 < 0$, the two-sided Fibonacci orbit of every integer
pair other than $(0, 0)$ contains a pair $(r, s)$ with $M(a, b, r, s)^2 \le |a^2 + ab - b^2|$,
where $M$ is Knapp's quantity `knappM`. The minimum argument `knappM_sq_bounds_of_ne_zero` gives
a pair of the orbit with $5M^2 \le a^2 + ab - b^2$ or $a^2 + ab - b^2 \le -M^2$, and the first
inequality cannot hold when $a^2 + ab - b^2 < 0$. The pair may have second coordinate $0$.
Knapp's Lemma 12 is the case of a good fraction $p/q$ in lowest terms.

## References

* [M. P. Knapp, *Fibonacci Generating Functions* (Lemma 12)][knapp2024fibonacci]
-/

namespace MetaMathlibExt

/-- **A small value of $M$ in the family of a nonzero pair when $a^2 + ab - b^2 < 0$.** Let $a$
and $b$ be integers with $a^2 + ab - b^2 < 0$, and let $p$ and $q$ be integers, not both zero.
For integers $r$ and $s$ put

$$M(a, b, r, s) = \frac{(2r + s)\big((b - a)r + as\big)}{s^2 - rs - r^2} - a + b,$$

a rational number, where the quotient is read as $0$ when $s^2 - rs - r^2 = 0$. Let
$(H_n)_{n \in \mathbb{Z}}$ be the two-sided integer sequence with $H_0 = p$, $H_1 = q$ and
$H_{n+2} = H_{n+1} + H_n$ for every integer $n$. Then some integer $n$ satisfies
$M(a, b, H_n, H_{n+1})^2 \le |a^2 + ab - b^2|$.

Source: [M. P. Knapp, *Fibonacci Generating Functions* (Lemma 12)][knapp2024fibonacci], which is
stated there for coprime $p$ and $q$ with $q \ne 0$ such that $\frac{(b - a)x + a}{1 - x - x^2}$
is an integer at $x = p/q$; derived here for every pair $(p, q) \ne (0, 0)$. -/
public theorem knappM_small_of_neg_of_ne_zero (a b p q : ℤ) (hD : a ^ 2 + a * b - b ^ 2 < 0)
    (hpq : (p, q) ≠ (0, 0)) :
    ∃ v ∈ fibonacciPairOrbit (p, q),
      knappM a b v.1 v.2 ^ 2 ≤ |((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ)| := by
  have hD' : ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ) < 0 := by exact_mod_cast hD
  obtain ⟨v, hv, h | h⟩ := knappM_sq_bounds_of_ne_zero a b p q hpq
  · exact ⟨v, hv, by nlinarith only [h, hD', sq_nonneg (knappM a b v.1 v.2)]⟩
  · exact ⟨v, hv, by rw [abs_of_neg hD']; linarith only [h]⟩

-- Lemma 12 keeps the source's coprimality and goodness hypotheses, which its proof does not use: it
-- applies `knappM_small_of_neg_of_ne_zero`, which needs only `(p, q) ≠ (0, 0)` besides the sign.
set_option linter.unusedVariables false in
/-- Lemma 12: if `a² + ab - b² < 0` and `p / q` (lowest terms) is good for
`(a, b)`, some consecutive pair `(H_n, H_{n+1})` of its family has
`M(a, b, H_n, H_{n+1})² ≤ |a² + ab - b²|`. The pairs include one with
`H_{n+1} = 0` when the family is the Fibonacci one, as in the paper's
remark on the example `(a, b) = (1, 11)` (`M(1, 11, 1, 0) = -10`); without it the bound fails for
`(a, b) = (1, 11)`, `x = 0` (least `|M|` over pairs with `H_{n+1} ≠ 0`
is `11 > √109`).

Source: Knapp, *Fibonacci Generating Functions*, Journal of Integer
Sequences 27 (2024), Article 24.3.1, Lemma 12 (`jis-2024-24.3.1-lem-12`). -/
@[nolint unusedArguments]
public theorem knappM_small_of_neg (a b p q : ℤ) (hD : a ^ 2 + a * b - b ^ 2 < 0)
    (hcop : Int.gcd p q = 1) (hq : q ≠ 0) (hgood : IsGibonacciGood a b ((p : ℚ) / q)) :
    ∃ v ∈ fibonacciPairOrbit (p, q),
      knappM a b v.1 v.2 ^ 2 ≤ |((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ)| :=
  knappM_small_of_neg_of_ne_zero a b p q hD fun h => hq (congrArg Prod.snd h)

end MetaMathlibExt
