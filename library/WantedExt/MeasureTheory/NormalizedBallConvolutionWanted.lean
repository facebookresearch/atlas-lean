/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convolution
public import MathlibExt.Algebra.Group.Indicator
public import WantedExt.Analysis.FriedrichsMollifierWanted

@[expose] public noncomputable section

namespace WantedExt.MeasureTheory.NormalizedBallConvolutionWanted

open _root_.MeasureTheory Filter
open scoped Convolution ENNReal Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.FriedrichsMollifierWanted (mollifierRescaled)

/-- **Convolution with a normalized ball indicator.** Let $n\in\mathbb N$ and let
$f\in L^1(\mathbb R^n)$ be real-valued. Write $B(x,r)$ for the open Euclidean ball
and $|B(x,r)|$ for its Lebesgue volume. Set
$K(y)=\mathbf1_{B(0,1)}(y)/|B(0,1)|$ and
$K_t(y)=t^{-n}K(y/t)$. For every $t>0$ and every $y$,
$K_t(y)=\mathbf1_{B(0,t)}(y)/|B(0,t)|$. For every $x$ and $t>0$,

$$(f*K_t)(x)=\int_{\mathbb R^n} f(y)K_t(x-y)\,dy
=\frac{1}{|B(x,t)|}\int_{B(x,t)}f(y)\,dy.$$

For every $t>0$, $f*K_t\in L^1(\mathbb R^n)$ and
$\|f*K_t\|_1\le\|f\|_1$. For Lebesgue-almost every $x$,
$(f*K_t)(x)\to f(x)$ as $t\downarrow0$. At every $x$,

$$\sup_{t>0}|(f*K_t)(x)|\le Mf(x),\qquad
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy.$$

Both suprema are taken in $[0,\infty]$.

Source: Juha Kinnunen, *Real Analysis* (Aalto University, 2026),
[§3.2, Example 3.10, p. 64](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=67),
[§3.1, Theorem 3.4, p. 60](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=63),
and [§2.3, Theorem 2.24, p. 46](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=49). -/
theorem_wanted normalizedBallConvolution (n : ℕ) (f : E n → ℝ)
    (hf : Integrable f volume) :
    let V : E n → ℝ → ℝ := fun x r => (volume (Metric.ball x r)).toReal
    let K : E n → ℝ := fun y => Set.indicatorOne (Metric.ball (0 : E n) 1) y / V 0 1
    let Kt : ℝ → E n → ℝ := mollifierRescaled K
    let C : ℝ → E n → ℝ := fun t => f ⋆ Kt t
    let M : E n → ℝ≥0∞ := fun x =>
      ⨆ (r : ℝ) (_ : 0 < r), ENNReal.ofReal ((∫ y in Metric.ball x r, |f y|) / V x r)
    (∀ t : ℝ, 0 < t → ∀ y : E n,
      Kt t y = Set.indicatorOne (Metric.ball (0 : E n) t) y / V 0 t) ∧
    (∀ t : ℝ, 0 < t → ∀ x : E n,
      C t x = (∫ y, f y * Kt t (x - y)) ∧
      C t x = (∫ y in Metric.ball x t, f y) / V x t) ∧
    (∀ t : ℝ, 0 < t →
      Integrable (C t) volume ∧ eLpNorm (C t) 1 volume ≤ eLpNorm f 1 volume) ∧
    (∀ᵐ x ∂(volume : Measure (E n)),
      Tendsto (fun t : ℝ => C t x) (𝓝[>] 0) (𝓝 (f x))) ∧
    (∀ x : E n, (⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal |C t x|) ≤ M x)

end WantedExt.MeasureTheory.NormalizedBallConvolutionWanted
