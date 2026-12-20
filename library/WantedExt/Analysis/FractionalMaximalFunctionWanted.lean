/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Analysis.FractionalMaximalFunctionWanted

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (spatialMean)

/-- **Fractional maximal function with a radius cutoff.** For $n \ge 1$,
$0 \le \alpha < n$, $0 < R \le \infty$, and a Lebesgue measurable real function
$f$ integrable on every bounded ball in $\mathbb{R}^n$, define
$M_{\alpha,R}f : \mathbb{R}^n \to [0,\infty]$ by
$M_{\alpha,R}f(x)=\sup_{0<r<R}\frac{r^\alpha}{|B(x,r)|}
\int_{B(x,r)}|f(z)|\,dz$.
Here $r$ ranges over finite real radii, $B(x,r)$ is the open Euclidean ball
centered at $x$, and $|B(x,r)|$ is its Lebesgue volume in standard coordinates.

Source: Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026),
[§5.5, Definition 5.51, p. 150](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=153).
-/
def_wanted fractionalMaximalFunction (n : ℕ) (hn : 1 ≤ n)
    (α : ℝ) (hα_nonneg : 0 ≤ α) (hα_lt : α < n)
    (R : ℝ≥0∞) (hR : 0 < R) (f : E n → ℝ)
    (hf : @Measurable (NullMeasurableSpace (E n) volume) ℝ _ _ f)
    (hf_ball : ∀ (x : E n) (r : ℝ), 0 < r → IntegrableOn f (Metric.ball x r)) :
    { M : E n → ℝ≥0∞ // ∀ x : E n,
      M x = ⨆ (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal r < R),
        ENNReal.ofReal (r ^ α * spatialMean (Metric.ball x r) (fun z => |f z|)) }

end WantedExt.Analysis.FractionalMaximalFunctionWanted
