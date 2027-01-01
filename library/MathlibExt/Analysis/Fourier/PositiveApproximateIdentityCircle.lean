/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Positive approximate identities on the circle

On the circle `𝕋 = ℝ/2πℤ`, a sequence of real functions `Kₙ` is a positive approximate identity
when each `Kₙ` is nonnegative with integral one over a period and, for every `δ > 0`, the integral
of `Kₙ` over the points at distance at least `δ` from `0` tends to zero.

## Implementation notes

The circle is `MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircleWanted.T`, Mathlib's
`AddCircle (2 * π)`. Integrals over the circle are written through the lift of a function to `ℝ`,
over `[-π, π]` with Lebesgue measure, so the circle has total length `2π` and the kernels are
normalized to have integral one, not mean one. The definition does not ask the kernels to be
continuous, since none of its conditions needs it.

## Main definitions

* `MathlibExt.Analysis.Fourier.IsPositiveApproximateIdentityCircle`.

## References

* J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001 (Chapter 7, §7.1,
  Definition 7.1, p. 151, (7.3)–(7.5), and p. 149) (not read; unverified)
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Analysis.Fourier

open MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircleWanted (T)

/-- **Positive approximate identity on the circle.** Let $\mathbb T = \mathbb R/2\pi\mathbb Z$ be
the circle, with the length measure $dy$ of total mass $2\pi$. A function $f$ on $\mathbb T$ is
integrated through its lift to $\mathbb R$, $\int_{-\pi}^{\pi} f(y)\,dy$, where a real number $y$
also stands for its class in $\mathbb T$. A sequence $(K_n)_{n \ge 0}$ of real functions on
$\mathbb T$ is a positive approximate identity if each $K_n$ is nonnegative, if
$\int_{-\pi}^{\pi} K_n(y)\,dy = 1$ for every $n$, and if, for every $\delta > 0$,

$$\lim_{n\to\infty}\int_{\{y\in[-\pi,\pi]:\ |y|\ge\delta\}}K_n(y)\,dy=0.$$

The definition does not require the functions $K_n$ to be continuous.

Source: J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001 (Chapter 7,
§7.1, Definition 7.1, p. 151, (7.3)–(7.5), and p. 149) (not read; unverified). -/
def IsPositiveApproximateIdentityCircle (K : ℕ → T → ℝ) : Prop :=
  (∀ n x, 0 ≤ K n x) ∧ (∀ n, ∫ y in -Real.pi..Real.pi, K n (y : T) = 1) ∧
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => ∫ y in {y : ℝ | y ∈ Set.Icc (-Real.pi) Real.pi ∧ δ ≤ |y|}, K n (y : T))
        atTop (𝓝 0)

end MathlibExt.Analysis.Fourier
