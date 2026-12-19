/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# An exceptional center for self-convolution

For an even Lebesgue-measurable function that is integrable but not square-integrable,
the self-convolution integral converges absolutely at almost every center, yet the
integral at the origin is infinite.
-/

public section

namespace WantedExt.MeasureTheory.SelfConvolutionExceptionalCenterWanted

open _root_.MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **An exceptional center for self-convolution.** Let $n \ge 1$ and let
$f : \mathbb{R}^n \to \mathbb{R}$ be Lebesgue measurable and even, with $f(-y) = f(y)$ for all $y$.
Suppose $f$ lies in $L^1(\mathbb{R}^n)$ but not in $L^2(\mathbb{R}^n)$. Then, for Lebesgue-almost
every center $x$, the self-convolution integral is absolutely convergent:
$\int_{\mathbb{R}^n} |f(y) f(x - y)| \, dy < \infty$. At $x = 0$, however, $f(y) f(-y) = |f(y)|^2$
is nonnegative, and the extended nonnegative Lebesgue integrals satisfy
$\int_{\mathbb{R}^n} f(y) f(-y) \, dy = \int_{\mathbb{R}^n} |f(y)|^2 \, dy = +\infty$.

Source: Juha Kinnunen, *Real Analysis* (Aalto University, 2026), §3.1, Remark 3.5, p. 61
(https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=64); Theorem 3.4, integrable-input
case, p. 60 (https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=63); Remarks 3.3(1)–(3),
completed Lebesgue measurability, pp. 58–59
(https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=61). -/
theorem_wanted self_convolution_exceptional_center (n : ℕ) (hn : 1 ≤ n)
    (f : E n → ℝ)
    (hfmeas : NullMeasurable f volume)
    (hfeven : Function.Even f)
    (hf1 : MemLp f 1 volume)
    (hf2 : ¬ MemLp f 2 volume) :
    (∀ᵐ x ∂volume, Integrable (fun y => f y * f (x - y)) volume) ∧
    ∫⁻ y, ‖f y * f (-y)‖₊ ∂volume = ∫⁻ y, ‖f y‖₊ ^ 2 ∂volume ∧
    ∫⁻ y, ‖f y‖₊ ^ 2 ∂volume = ⊤

end WantedExt.MeasureTheory.SelfConvolutionExceptionalCenterWanted
