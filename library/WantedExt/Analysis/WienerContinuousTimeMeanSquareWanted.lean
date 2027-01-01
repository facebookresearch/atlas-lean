/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.Function.BoundedMeasurable
public import MathlibExt.MeasureTheory.VectorMeasure.ComplexIntegral
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

open MeasureTheory Filter
open MathlibExt.MeasureTheory.Function
open MathlibExt.MeasureTheory.VectorMeasure
open scoped Topology

namespace WantedExt.Analysis.WienerContinuousTimeMeanSquareWanted

/-- **Wiener's continuous-time mean-square formula on the real line.** Let $\mu$ be a finite complex
Borel measure on $\mathbb{R}$, with Fourier transform $\widehat{\mu}(t) = \int_{\mathbb{R}} e^{-itx}
\, d\mu(x)$ for $t \in \mathbb{R}$. Then the family of squared atomic masses $|\mu(\{x\})|^2$, $x
\in \mathbb{R}$, is summable, and $\lim_{T \to +\infty} \frac{1}{T} \int_0^T |\widehat{\mu}(t)|^2 \,
dt = \sum_{x \in \mathbb{R}} |\mu(\{x\})|^2$.

Sources: Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, AMS Graduate Studies in Mathematics 157, §5.2, Theorem 5.5 (Wiener), (5.13)–(5.14) and proof, pp. 150–151 (https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162). -/
theorem_wanted wiener_continuous_time_mean_square
    (μ : ComplexMeasure ℝ)
    (kernel : ℝ → BoundedMeasurableFunction ℝ)
    (hkernel : ∀ t x, kernel t x = Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) :
    Summable (fun x : ℝ => ‖μ {x}‖ ^ 2) ∧
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖complexIntegral μ (kernel t)‖ ^ 2)
      atTop (𝓝 (∑' x : ℝ, ‖μ {x}‖ ^ 2))

end WantedExt.Analysis.WienerContinuousTimeMeanSquareWanted
