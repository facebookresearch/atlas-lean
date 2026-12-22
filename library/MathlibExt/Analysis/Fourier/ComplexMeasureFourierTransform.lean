/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.VectorMeasure.ComplexIntegral

/-!
# Fourier transforms of complex measures on the real line

For a complex measure `μ` on the Borel sets of `ℝ`, this file defines

* `fourierTransform μ t`: the integral of `x ↦ exp(-i t x)` against `μ`, the value at `t` of the
  Fourier transform of `μ`.

## Implementation notes

The phase `x ↦ exp(-i t x)` is a bounded measurable function, so the transform is the pairing
`complexIntegral` of `μ` with it. Mathlib's `MeasureTheory.charFun` is the transform of a finite
positive measure with the opposite sign in the exponent, `charFun ν t = ∫ exp(i t x) dν(x)`, and
Mathlib's `FourierTransform.fourier` (`𝓕`) transforms functions, with the phase `exp(-2πi t x)` on
`ℝ`. `SignedMeasureFourierUniqueness.eq_of_integral_exp_eq` writes the integral of `exp(i ⟪x, u⟫)`
against a finite signed measure inline, with the opposite sign, in a uniqueness theorem.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics*][teschl2014mathematical]
-/

@[expose] public section

open MeasureTheory MathlibExt.MeasureTheory.Function MathlibExt.MeasureTheory.VectorMeasure

namespace MathlibExt.MeasureTheory.ComplexMeasure

/-- **Fourier transform of a finite complex Borel measure on the line.** Let $\mu$ be a complex
measure on the Borel sets of $\mathbb{R}$, so that its values are finite. Its Fourier transform
at $t \in \mathbb{R}$ is

$$\widehat\mu(t) = \int_{\mathbb{R}} e^{-itx}\, d\mu(x),$$

the integral against $\mu$ of the bounded measurable function $x \mapsto e^{-itx}$, whose modulus
is $1$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§5.2, Theorem 5.5, (5.13),
p. 150)][teschl2014mathematical]. -/
noncomputable def fourierTransform (μ : ComplexMeasure ℝ) (t : ℝ) : ℂ :=
  complexIntegral μ <| BoundedMeasurableFunction.ofBound _
    (Continuous.measurable (by fun_prop :
      Continuous fun x : ℝ ↦ Complex.exp (↑(-(t * x)) * Complex.I)))
    1 fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le

end MathlibExt.MeasureTheory.ComplexMeasure
