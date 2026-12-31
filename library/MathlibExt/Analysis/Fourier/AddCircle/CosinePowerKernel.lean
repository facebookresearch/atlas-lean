/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic
public import MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircle

/-! # Cosine-power kernels on the circle -/

@[expose] public section

open Real MeasureTheory
open MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircleWanted (T)

namespace AddCircle

/-- **Normalized powers of one plus cosine.** For a natural number $n$, the real kernel on
$\mathbb R/(2\pi\mathbb Z)$ is $K_n(x)=c_n(1+\cos x)^n$, where
$c_n=\left(\int_{-\pi}^{\pi}(1+\cos y)^n\,dy\right)^{-1}$ uses ordinary length measure.
For $n = 0$ this is the constant kernel $(2\pi)^{-1}$; the source's kernel, defined for a
positive integer $n$, is the special case $n \ge 1$.

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis* (§7.1, proof of Theorem 7.3,
p. 152, (7.7)–(7.8))][hunter2001applied] (not read; unverified). -/
noncomputable def cosinePowerKernel (n : ℕ) (x : T) : ℝ :=
  (∫ y in Set.Icc (-π) π, (1 + cos y) ^ n)⁻¹ * (1 + cos_periodic.lift x) ^ n

end AddCircle
