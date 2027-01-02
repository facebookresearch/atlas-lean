/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Interval.Set.Basic

/-!
# Static point-load problem with two simple supports

The Euler–Bernoulli model of a uniform beam carrying a point load between two pins: the
distributional equation tested against compactly supported smooth functions, with zero
deflection and zero curvature at both pins.
-/

@[expose] public section

namespace WantedExt.Physics.SimplySupportedPointLoadWanted

open MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

/-- **Static point-load problem with two simple supports.** A uniform beam occupies $0 \le x \le L$
with positive constant bending stiffness $EI > 0$. A downward force of magnitude $F > 0$ acts at
the interior point $a$ with $0 < a < L$, and the deflection $y$ is positive upward. The static
Euler–Bernoulli model is $EI\,y^{(4)} = -F\delta_a$ on $(0, L)$ with pinned ends
$y(0) = y''(0) = y(L) = y''(L) = 0$. The point load is a distribution whose value on a smooth
compactly supported test function $\varphi$ on $(0, L)$ is $-F\varphi(a)$, so $y$ satisfies
$EI\int y\,\varphi^{(4)} = -F\varphi(a)$ for every such $\varphi$. The deflection is twice
continuously differentiable on the closed beam $0 \le x \le L$, with $y''(0)$ and $y''(L)$
one-sided second derivatives at the pins, and the span $L$ is positive. The independent variable
is the position $x$ along the beam.

Sources: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, sixth edition,
version 6.11, §6.4.4, equation, sign convention, Figure 6.4 and endpoint conditions on p. 317;
§6.4.2, point-mass sampling on p. 314, where the delta function is treated informally as a
generalized function used under an integral. The test-function reading of the point load is this
page's. https://www.jirka.org/diffyqs/diffyqs.pdf -/
public def_wanted IsSimplySupportedPointLoadSolution (EI L F a : ℝ) (y : E 1 → ℝ) :
    { P : Prop //
      P ↔
        (0 < EI ∧
          0 < L ∧
          0 < F ∧
          a ∈ Set.Ioo 0 L ∧
          ContDiffOn ℝ 2 y { x | x 0 ∈ Set.Icc 0 L } ∧
          (∀ φ : E 1 → ℝ,
            IsTestFunctionOn { x | x 0 ∈ Set.Ioo 0 L } φ →
              EI * (∫ x, y x * mixedDeriv (fun _ => 4) φ x) =
                -F * φ (EuclideanSpace.single 0 a)) ∧
          y (EuclideanSpace.single 0 0) = 0 ∧
          y (EuclideanSpace.single 0 L) = 0 ∧
          iteratedFDerivWithin ℝ 2 y { x | x 0 ∈ Set.Icc 0 L }
            (EuclideanSpace.single 0 0) = 0 ∧
          iteratedFDerivWithin ℝ 2 y { x | x 0 ∈ Set.Icc 0 L }
            (EuclideanSpace.single 0 L) = 0) }

end WantedExt.Physics.SimplySupportedPointLoadWanted
