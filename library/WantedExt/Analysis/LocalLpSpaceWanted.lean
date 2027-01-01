/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace WantedExt.Analysis.LocalLpSpaceWanted

/-- **Local $L^p$ space and its distance on an open set.** For an open set
$\Omega\subseteq\mathbb R^n$, the carrier of $L^p_{\mathrm{loc}}(\Omega)$ consists
of measurable real functions modulo equality almost everywhere on $\Omega$ whose
restrictions to every compact $K\subseteq\Omega$ belong to $L^p(K)$. Write
$\|h\|_{p,K}=\left(\int_K |h(x)|^p\,dx\right)^{1/p}$. Local convergence to $f$
means that $\|g-f\|_{p,K}$ tends to zero for every such $K$.

For each integer $j\ge 1$, let $K_j$ consist of the points $x\in\Omega$ with
$|x|\le j$ and $|x-z|\ge 1/j$ for every $z\notin\Omega$, using Euclidean length.
The distance is $d_p(f,g)=\sum_{j=1}^{\infty}\min\{2^{-j},\|f-g\|_{p,K_j}\}$.
The assumptions $n\ge 1$, $\Omega$ open, and $1\le p<\infty$ are the page's setting:
openness makes the sets $K_j$ exhaust $\Omega$ and $p\ge 1$ gives the triangle
inequality, so they are what make $d_p$ a metric; the defining formulas do not refer to them.

Source: H. Hanche-Olsen and H. Holden, *The Kolmogorov–Riesz compactness theorem*,
Expositiones Mathematicae 28 (2010), 385–394; arXiv:0906.4883v2, §3, p. 5. -/
def_wanted localLpSpace (n : ℕ) (_hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (_hΩ : IsOpen Ω)
    (p : ℝ≥0∞) (_hp : 1 ≤ p) (_hpTop : p < ⊤) :
    let E := EuclideanSpace ℝ (Fin n)
    let μ : Measure E := volume
    let F := { f : E →ₘ[μ.restrict Ω] ℝ //
      ∀ K : Set E, IsCompact K → K ⊆ Ω →
        ∃ u : Lp ℝ p (μ.restrict K), ∀ᵐ x ∂(μ.restrict K), f x = u x }
    let q (K : Set E) (f g : F) : ℝ :=
      (eLpNorm (fun x : E => f.1 x - g.1 x) p (μ.restrict K)).toReal
    let piece (j : ℕ) : Set E :=
      {x | x ∈ Ω ∧ ‖x‖ ≤ (j : ℝ) ∧
        ∀ z : E, z ∉ Ω → (1 : ℝ) / (j : ℝ) ≤ dist x z}
    { m : MetricSpace F //
      let d : F → F → ℝ := @dist F m.toPseudoMetricSpace.toDist
      (∀ f g : F,
        HasSum (fun i : ℕ =>
          min ((1 / 2 : ℝ) ^ (i + 1)) (q (piece (i + 1)) f g)) (d f g)) ∧
      (∀ (l : Filter F) (f : F),
        Tendsto (fun g : F => d g f) l (𝓝 (0 : ℝ)) ↔
          ∀ K : Set E, IsCompact K → K ⊆ Ω →
            Tendsto (fun g : F => q K g f) l (𝓝 (0 : ℝ))) }

end WantedExt.Analysis.LocalLpSpaceWanted
