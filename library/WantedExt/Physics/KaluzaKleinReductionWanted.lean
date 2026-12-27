/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Relativity.KaluzaKleinDefs

/-!
# Kaluza–Klein reduction on a circle

The target is stated with the definitions of `PhyslibExt.Relativity.KaluzaKleinDefs`.
-/

@[expose] public section

open KaluzaKlein
open scoped ContDiff Manifold

namespace WantedExt.Physics.KaluzaKlein

local notation "I₄" => 𝓘(ℝ, Coord 4)

/-- **Kaluza–Klein reduction of five-dimensional gravity on a circle.** The ATLAS roadmap
states the following reduction. On any smooth four-manifold $M$, take a smooth metric $g$ of
signature $(-,+,+,+)$, a smooth one-form $A$ and a positive smooth function $\phi$. Write the
circle as $\mathbb R/L\mathbb Z$ with $L>0$. The metric $\hat g=g+\phi^2(dy+A)^2$ on the
product, represented on the cover by its periodic lift, is smooth, Lorentzian and invariant
under fibre translations. Conversely every such invariant Lorentzian metric with spacelike
fibre comes from unique data. For smooth real $f$ on $M$, adding $f$ to $y$ modulo $L$ is a
diffeomorphism pulling $\hat g$ back to the metric for $A+df$ with $g,\phi$ unchanged, and
preserves $F=dA$.

In each smooth chart put $v=\sqrt{-\det g}$, $Q=F_{ij}F^{ij}$ (raise indices with $g$),
$B=\partial_i(vg^{ij}\partial_j\phi)$ and $\Box\phi=\nabla^i\nabla_i\phi=B/v$. Use the
Ricci contraction $R_{ij}=R^k{}_{ikj}$ with derivative terms
$\partial_k\Gamma^k_{ji}-\partial_j\Gamma^k_{ki}$ and scalar $R=g^{ij}R_{ij}$.
Then $\det\hat g=\phi^2\det g$, $\hat R=R-\phi^2 Q/4-2\Box\phi/\phi$ and
$\hat R_{yy}=-\phi\Box\phi+\phi^4 Q/4$. Integrating the lifted Einstein–Hilbert density
$\hat R\sqrt{-\det\hat g}$ over one period gives $Lv(\phi R-\phi^3 Q/4)-2LB$. For small
smooth variations of all three fields supported in a compact subset of the chart, dropping
the divergence preserves the change in action (integrate the difference of densities).

Pointwise, vanishing lifted Ricci curvature is equivalent to the system
$G_{ij}=\phi^2 T_{ij}/2+(\nabla_i\nabla_j\phi-g_{ij}\Box\phi)/\phi$,
$\nabla_i(\phi^3 F^{ij})=0$, $\Box\phi=\phi^3 Q/4$, where $G_{ij}=R_{ij}-Rg_{ij}/2$ and
$T_{ij}=F_{ik}F_j{}^k-g_{ij}Q/4$. For $\phi=1$ identically they reduce to $G=T/2$,
$\nabla_i F^{ij}=0$ and $Q=0$.

Source: ATLAS, *Kaluza–Klein reduction of five-dimensional gravity on a circle*, setting and
items 1–4, including its sign conventions, except item 4's equivalence of the reduced system with
the Euler–Lagrange equations of the reduced density, which is not stated here. The page cites
[J. M. Overduin and P. S. Wesson,
*Kaluza–Klein gravity* (§§3.2–3.4, equations (4)–(9))][overduin1997kaluza] (not read; unverified).
The target follows the page, not a claim that the article proves every clause. -/
public theorem_wanted reduction (M : Type*) [TopologicalSpace M] [ChartedSpace (Coord 4) M]
    [IsManifold I₄ ∞ M] (L : ℝ) (hL : 0 < L) :
    (∀ d : Data M, ∃ G : CoverMetric M, d.Matches G ∧ Invariant G ∧ SpacelikeFibre G ∧
      d.Gauge G L ∧ ∀ e ∈ IsManifold.maximalAtlas I₄ ∞ M,
        (d.components e).Reduction e.target L) ∧
    (∀ G : CoverMetric M, Invariant G → SpacelikeFibre G → ∃! d : Data M, d.Matches G)

end WantedExt.Physics.KaluzaKlein
