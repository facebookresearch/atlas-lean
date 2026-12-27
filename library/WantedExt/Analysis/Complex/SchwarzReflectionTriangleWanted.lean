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

open Filter Set MathlibExt.Analysis.Complex.ContinuousHolomorphicOffAxesEntireWanted
open scoped Topology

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

For $\sigma\in\{1,-1\}$ suppose the whole triangle lies in the closed half-plane
$\sigma\operatorname{Im}z\ge 0$, allowing a vertex or an edge on the real axis. The claim also
states that the boundary integrals of $F$ on $T+\sigma i\varepsilon$, in the same vertex order,
are zero for all sufficiently small $\varepsilon>0$ and converge to the boundary integral on
$T$ as $\varepsilon\downarrow 0$.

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
    let boundary (w : ℂ) :=
      let p := fun i ↦ T.points i + w
      curveIntegral ω (.segment (p 0) (p 1)) + curveIntegral ω (.segment (p 1) (p 2)) +
        curveIntegral ω (.segment (p 2) (p 0))
    boundary 0 = 0 ∧
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → T.closedInterior ⊆ {z | 0 ≤ σ * z.im} →
        let shifted := fun ε : ℝ ↦ boundary (↑(σ * ε) * I)
        Tendsto shifted (𝓝[>] 0) (𝓝 (boundary 0)) ∧ ∀ᶠ ε in 𝓝[>] 0, shifted ε = 0

end Complex
