/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import MathlibExt.Analysis.Complex.ContinuousHolomorphicOffAxesEntire

/-! # Triangle integrals across the real axis in Schwarz reflection -/

open Set MathlibExt.Analysis.Complex.ContinuousHolomorphicOffAxesEntireWanted

namespace Complex

/-- **Triangle integrals in Schwarz reflection.** Let $U$ be a nonempty connected open subset
of $\mathbb C$ invariant under conjugation. Suppose $f$ is continuous on
$U\cap\{\operatorname{Im}z\ge 0\}$, holomorphic on $U\cap\{\operatorname{Im}z>0\}$ and real-valued
on $U\cap\mathbb R$. On $U$, let $F(z)=f(z)$ for $\operatorname{Im}z\ge 0$ and
$F(z)=\overline{f(\bar z)}$ for $\operatorname{Im}z<0$.

The claim attributed to Lebl is that $\int_{\partial T}F(z)\,dz=0$ for every nondegenerate
triangle $T$ whose closed filled region lies in $U$, even when $T$ crosses the real axis.
The boundary integral is the sum of the three oriented segment integrals in vertex order
$0\to 1\to 2\to 0$.

Source: [Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*
(v1.10, §10.1, proof of Theorem 10.1.1, pp. 220–221,
Figure 10.1)][lebl2026gcca] (not read; unverified). -/
theorem_wanted triangleIntegral_schwarzReflection_eq_zero {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsConnected U) (hsymm : MapsTo star U U) {f F : ℂ → ℂ}
    (hcont : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hhol : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hreal : MapsTo f (U ∩ realAxis) realAxis)
    (hupper : EqOn F f (U ∩ {z | 0 ≤ z.im}))
    (hlower : ∀ z ∈ U, z.im < 0 → F z = star (f (star z)))
    (T : Affine.Triangle ℝ ℂ) (hT : T.closedInterior ⊆ U) :
    let ω := fun z ↦ F z • ContinuousLinearMap.id ℂ ℂ
    curveIntegral ω (.segment (T.points 0) (T.points 1)) +
      curveIntegral ω (.segment (T.points 1) (T.points 2)) +
      curveIntegral ω (.segment (T.points 2) (T.points 0)) = 0

end Complex
