/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.UniformSpace.Basic

open MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem

namespace WantedExt.MeasureTheory.ConvolutionUniformContinuousWanted

/-- **Uniform continuity of convolution at conjugate exponents.** Let $n \ge 1$ and let
$1 \le p \le \infty$ with conjugate exponent $p'$ satisfying $1/p + 1/p' = 1$, where
$1/\infty = 0$. For real Lebesgue-measurable representatives $f \in L^p(\mathbb{R}^n)$ and
$g \in L^{p'}(\mathbb{R}^n)$, the convolution
$F(x) = \int_{\mathbb{R}^n} f(x-y)\, g(y)\, dy$ converges absolutely at every
$x \in \mathbb{R}^n$. The resulting function $F$ is uniformly continuous on $\mathbb{R}^n$ and
satisfies $\sup_x |F(x)| \le \|f\|_p\, \|g\|_{p'}$. Moreover, when $p < \infty$, writing
$(\tau_h f)(y) = f(y + h)$ for the translate of $f$, one has
$|F(x+h) - F(x)| \le \|\tau_h f - f\|_p\, \|g\|_{p'}$ for all $x, h \in \mathbb{R}^n$. The condition
$n\ge1$ is the source's setting; the specification does not use it.

Source: Juha Kinnunen, *Real Analysis*, Aalto University, 2026, §3.1, Theorem 3.7, p. 61
(https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=64) and its translation estimate
and proof, p. 62 (https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=65); §1.7,
Theorem 1.61, pp. 30–31 (https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=33). -/
theorem_wanted uniformContinuous_convolution {n : ℕ} (_hn : 1 ≤ n) {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (f g : E n → ℝ)
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    (∀ x, Integrable (fun y => f (x - y) * g y) volume) ∧
      UniformContinuous (fun x => ∫ y, f (x - y) * g y) ∧
      (∀ x, ‖∫ y, f (x - y) * g y‖ₑ ≤ eLpNorm f p volume * eLpNorm g q volume) ∧
      (p < ∞ → ∀ x h, ‖(∫ y, f (x + h - y) * g y) - ∫ y, f (x - y) * g y‖ₑ ≤
        eLpNorm (fun y => f (y + h) - f y) p volume * eLpNorm g q volume)

end WantedExt.MeasureTheory.ConvolutionUniformContinuousWanted
