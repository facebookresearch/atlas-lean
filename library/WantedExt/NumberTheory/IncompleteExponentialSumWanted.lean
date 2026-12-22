/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.TwistedCompleteExponentialSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import MathlibExt.NumberTheory.IncompleteExponentialSum
public import MathlibExt.NumberTheory.LogarithmicCompletion
public import MathlibExt.NumberTheory.ReciprocalSineSum
public import MathlibExt.NumberTheory.WeightedSineSum
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteMonicCubicSumLt
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLt
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteCubicSumLe

/-!
# Explicit estimates for incomplete exponential sums (statements)

Statement-only targets from Todd Cochrane, *Explicit Estimates for Incomplete Exponential
Sums*. The incomplete sum `S_p(f, B) = ∑_{x=1}^{B} e_p(f(x))`, with `e_p(t) = e^{2πit/p}`, is
written out inline: `∑ x ∈ Finset.Icc 1 B, Complex.exp (2 * π * I * f(x) / p)`. The maximum
`Φ(f, p) = max_{0 ≤ y ≤ p-1} |∑_{x=1}^{p} e_p(f(x) + y x)|` of (1.1) is written inline as a
`Finset.sup` of `‖·‖₊` over `Finset.range p`, and `d_p(f)` as the `natDegree` of the image of
`f` in `(ZMod p)[X]`.

Lemma 2.2 is proved in `MathlibExt.NumberTheory.TwistedCompleteExponentialSum` and
Lemma 3.1 in `MathlibExt.NumberTheory.IncompleteExponentialSum`. Lemma 2.1 and Corollary 1.1
are proved in `MathlibExt.NumberTheory.LogarithmicCompletion`. The reciprocal sine bound is
proved in `MathlibExt.NumberTheory.ReciprocalSineSum`, together with the bound
`sum_min_one_div_abs_sin_lt` for the sum with each term capped at the length.
Lemmas 3.4 and 3.5 are proved in `MathlibExt.NumberTheory.WeightedSineSum`.
`norm_incomplete_monic_cubic_sum_lt` is proved in
`MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteMonicCubicSumLt`.
`norm_incomplete_quadratic_sum_lt` is proved in
`MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLt`.
-/

namespace MetaMathlibExt

open Complex Finset

@[expose] public section

/-- **Trigonometric polynomials bounding the indicator of an arc.** Let $a \le b$ be real
numbers with $b - a < 1$ and let $K \ge 1$ be an integer. Let $\chi(x) = 1$ if
$a \le x - n \le b$ for some integer $n$, and $\chi(x) = 0$ otherwise. Then there are complex
numbers $\alpha_-(k)$ and $\alpha_+(k)$, for $k \in \mathbb{Z}$, with
$\alpha_\pm(0) = b - a \pm \frac{1}{K+1}$, such that for every real $x$ the trigonometric
polynomials $S_\pm(x) = \sum_{k=-K}^{K} \alpha_\pm(k) e^{2\pi i k x}$ are real and satisfy
$S_-(x) \le \chi(x) \le S_+(x)$.

Only the constant coefficients and the pointwise bounds are stated; no bounds on the
coefficients $\alpha_\pm(k)$ with $k \ne 0$ are asserted.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Lemma 4.1 (`integers-2025-A48-lem-4-1`). -/
public theorem_wanted exists_trigPoly_minorant_majorant (a b : ℝ) (hab : a ≤ b)
    (hlen : b - a < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ αm αp : ℤ → ℂ,
      αm 0 = ((b - a - 1 / (K + 1) : ℝ) : ℂ) ∧ αp 0 = ((b - a + 1 / (K + 1) : ℝ) : ℂ) ∧
      ∀ x : ℝ,
        let Sm := ∑ k ∈ Icc (-(K : ℤ)) K, αm k * exp (2 * Real.pi * I * k * x)
        let Sp := ∑ k ∈ Icc (-(K : ℤ)) K, αp k * exp (2 * Real.pi * I * k * x)
        let ind : ℝ := Set.indicator {y : ℝ | ∃ n : ℤ, a ≤ y - n ∧ y - n ≤ b} 1 x
        Sm.im = 0 ∧ Sp.im = 0 ∧ Sm.re ≤ ind ∧ ind ≤ Sp.re

/-- **Explicit completion bound for incomplete exponential sums.** Let $p$ be a prime, write
$e_p(t) = e^{2\pi i t/p}$, let $f$ be a polynomial with integer coefficients whose reduction
modulo $p$ has degree at least $2$, and let $B$ be an integer with $1 \le B \le p$. Put
$\Phi(f, p) = \max_{0 \le y \le p-1} \left|\sum_{x=1}^{p} e_p(f(x) + yx)\right|$. Then
$\left|\sum_{x=1}^{B} e_p(f(x))\right| \le
\min\left\{\frac{2}{\pi^2} \log p + 3.29 + \frac{B}{p},
\frac{4}{\pi^2} \log p + \frac{B}{p} + 0.35\right\} \Phi(f, p)$.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Theorem 1.1 (`integers-2025-A48-thm-1-1`). -/
public theorem_wanted norm_incompleteSum_le_min_mul_sup (p : ℕ) (hp : p.Prime)
    (f : Polynomial ℤ) (hf : 2 ≤ (f.map (Int.castRingHom (ZMod p))).natDegree) (B : ℕ)
    (hB₁ : 1 ≤ B) (hB₂ : B ≤ p) :
    ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((f.eval (x : ℤ) : ℤ) : ℂ) / p)‖ ≤
      min (2 / Real.pi ^ 2 * Real.log p + 3.29 + B / p)
          (4 / Real.pi ^ 2 * Real.log p + B / p + 0.35) *
        (((range p).sup fun y : ℕ =>
          ‖∑ x ∈ Icc 1 p,
            exp (2 * Real.pi * I * ((f.eval (x : ℤ) + y * x : ℤ) : ℂ) / p)‖₊ : NNReal) : ℝ)

/-- **Uniform bound for incomplete quadratic exponential sums.** Let $p$ be a prime, write
$e_p(t) = e^{2\pi i t/p}$, let $a, b, c$ be integers with $p \nmid a$, and let $B$ be an integer
with $1 \le B \le p$. Then $\left|\sum_{x=1}^{B} e_p(a x^2 + b x + c)\right| <
\sqrt{p} + \sqrt{\frac{2}{\pi} p \log p + \frac{p}{2}}$.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Corollary 6.1 (`integers-2025-A48-cor-6-1`). -/
public theorem_wanted norm_incomplete_quadratic_sum_lt_sqrt_add_sqrt (p : ℕ) (hp : p.Prime)
    (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ a) (B : ℕ) (hB₁ : 1 ≤ B) (hB₂ : B ≤ p) :
    ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 2 + b * x + c : ℤ) : ℂ) / p)‖ <
      Real.sqrt p + Real.sqrt (2 / Real.pi * p * Real.log p + p / 2)

/-- **Explicit asymptotic for the logarithmic mean of the divisor function.** Let $\tau(n)$ be
the number of positive divisors of $n$ and let $\gamma$ be the Euler–Mascheroni constant. There
is a real constant $C$ such that $\sum_{k=1}^{N} \frac{\log k}{k} - \frac{(\log N)^2}{2}$ tends
to $\frac{\gamma^2 - C}{2}$ as $N \to \infty$ and such that for every real $x \ge 2$,
$\left|\sum_{1 \le n \le x} \frac{\tau(n)}{n} -
\left(\frac{(\log x)^2}{2} + 2\gamma \log x + C\right)\right| \le \frac{2.1 \log x}{x^{2/3}}$.

The first condition says that $C = \gamma^2 - 2\gamma_1$, where
$\gamma_1 = \lim_{N \to \infty} \left(\sum_{k=1}^{N} \frac{\log k}{k} - \frac{(\log N)^2}{2}\right)$
is the first Stieltjes constant.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Lemma 7.1 (`integers-2025-A48-lem-7-1`). -/
public theorem_wanted exists_sum_card_divisors_div_sub_le :
    ∃ C : ℝ,
      Filter.Tendsto
          (fun N : ℕ => ∑ k ∈ Icc 1 N, Real.log k / k - Real.log N ^ 2 / 2)
          Filter.atTop (nhds ((Real.eulerMascheroniConstant ^ 2 - C) / 2)) ∧
        ∀ x : ℝ, 2 ≤ x →
          |∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) / n -
              (Real.log x ^ 2 / 2 + 2 * Real.eulerMascheroniConstant * Real.log x + C)| ≤
            2.1 * Real.log x / x ^ ((2 : ℝ) / 3)

end

end MetaMathlibExt
