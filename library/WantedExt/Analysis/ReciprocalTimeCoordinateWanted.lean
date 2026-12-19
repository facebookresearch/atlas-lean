/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

namespace WantedExt.Analysis.ReciprocalTimeCoordinateWanted

open MeasureTheory Filter Topology

/-- **Reciprocal time coordinate.** For the real scalar equation $x' = f(x)$ with
continuous $f$, the time coordinate based at $c$ on an interval where $f$ does not
vanish is $F_c(u) = \int_c^u \frac{dv}{f(v)}$. When $f(c) = 0$ and $f$ does not
vanish just to the right of $c$, the coordinate based at that endpoint is instead
given by $F_c(c) = 0$ and the finite improper integral
$F_c(u) = \lim_{b \downarrow c} \int_b^u \frac{dv}{f(v)}$ wherever this limit
exists in $\mathbb{R}$.

The bundled subtype records the function together with both defining equations:
the oriented-integral formula on every interval containing the base point on which
the right-hand side never vanishes, and the endpoint value together with the
improper-integral formula on every right neighbourhood on which it never vanishes.

Source: Gerald Teschl, _Ordinary Differential Equations and Dynamical Systems_,
AMS Graduate Studies in Mathematics 140, §1.3, (1.20)–(1.23), p. 9, and
(1.30)–(1.32), p. 10
(https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=20). Teschl
writes the oriented integral and the convergent improper integral in (1.20) and
(1.30)-(1.32) but does not define a time coordinate based at an endpoint, so the
endpoint definition with $F_c(c) = 0$ and the limit as $b \downarrow c$ is this
formalization's reading of (1.30)-(1.32). -/
def_wanted reciprocalTimeCoordinate (f : ℝ → ℝ) (c : ℝ) (hf : Continuous f) :
    { F : ℝ → ℝ //
      (∀ I : Set ℝ, Convex ℝ I → c ∈ I → (∀ v ∈ I, f v ≠ 0) →
        ∀ u ∈ I, F u = ∫ v in c..u, (f v)⁻¹)
      ∧ (f c = 0 →
        ∀ δ : ℝ, 0 < δ → (∀ v ∈ Set.Ioo c (c + δ), f v ≠ 0) →
          F c = 0 ∧
            ∀ u ∈ Set.Ioo c (c + δ), ∀ L : ℝ,
              Tendsto (fun b : ℝ => ∫ v in b..u, (f v)⁻¹) (𝓝[>] c) (𝓝 L) →
              F u = L) }

end WantedExt.Analysis.ReciprocalTimeCoordinateWanted
