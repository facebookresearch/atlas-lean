/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.IncompleteExponentialSumExistsTrigPolyMinorantMajorant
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
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLtSqrtAddSqrt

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
The uniform bound for `1 ≤ B ≤ p` is proved in
`MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLtSqrtAddSqrt`.
-/

namespace MetaMathlibExt

open Complex Finset

@[expose] public section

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

end

end MetaMathlibExt
