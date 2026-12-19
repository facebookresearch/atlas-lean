/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

/-!
# Pointwise recovery by concentrating Euclidean kernels
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

namespace WantedExt.Analysis.ConcentratingEuclideanKernelsWanted

/-- **Pointwise recovery by concentrating Euclidean kernels.** Let $n \ge 1$ and, for each
$\varepsilon > 0$, let $K_\varepsilon : \mathbb{R}^n \to \mathbb{C}$ be Lebesgue integrable.
Assume that $\int K_\varepsilon(y)\,dy = 1$, that
$\sup_{\varepsilon > 0}\int |K_\varepsilon(y)|\,dy < \infty$, and that for every $\delta > 0$,
$\int_{|y| > \delta}|K_\varepsilon(y)|\,dy \to 0$ as $\varepsilon \downarrow 0$.

For every bounded, Lebesgue integrable $f : \mathbb{R}^n \to \mathbb{C}$ and every point $x$
at which $f$ is continuous,
$$\int K_\varepsilon(y)f(x-y)\,dy \longrightarrow f(x).$$
If $f$ is continuous and vanishes outside a compact set, then
$$\sup_{x \in \mathbb{R}^n}\left|\int K_\varepsilon(y)f(x-y)\,dy - f(x)\right|
\longrightarrow 0.$$
Both limits are taken as $\varepsilon \downarrow 0$; all integrals use Lebesgue measure.

Source: Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025,
§3.8, Definition 3.19 and Theorem 3.20,
[pp. 81–82](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=84)
([proof, p. 82](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=85)). -/
theorem_wanted tendsto_convolution_of_concentrating_kernels
    (n : ℕ) (hn : 1 ≤ n) (K : ℝ → Rn n → ℂ)
    (hK : ∀ ε : ℝ, 0 < ε → Integrable (K ε) volume)
    (hunit : ∀ ε : ℝ, 0 < ε → (∫ y : Rn n, K ε y ∂volume) = 1)
    (hmass : BddAbove (Set.range fun ε : Set.Ioi (0 : ℝ) =>
      ∫ y : Rn n, ‖K (ε : ℝ) y‖ ∂volume))
    (hconcentration : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun ε : ℝ => ∫ y in {y : Rn n | δ < ‖y‖}, ‖K ε y‖ ∂volume)
        (𝓝[>] 0) (𝓝 (0 : ℝ)))
    (f : Rn n → ℂ)
    (hf_bounded : Bornology.IsBounded (Set.range f))
    (hf_integrable : Integrable f volume) :
    (∀ x : Rn n, ContinuousAt f x →
      Tendsto (fun ε : ℝ => ∫ y : Rn n, K ε y * f (x - y) ∂volume)
        (𝓝[>] 0) (𝓝 (f x))) ∧
    (Continuous f → HasCompactSupport f →
      Tendsto (fun ε : ℝ => ⨆ x : Rn n,
        ‖(∫ y : Rn n, K ε y * f (x - y) ∂volume) - f x‖)
        (𝓝[>] 0) (𝓝 (0 : ℝ)))

end WantedExt.Analysis.ConcentratingEuclideanKernelsWanted
