/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Geometry.SurfaceTangentPlaneWanted

/-!
# First variation of the energy of paths on a surface

The first variation of the energy of a family of paths with fixed endpoints in a smooth embedded
surface.
-/

public section

namespace WantedExt.Geometry.SurfaceEnergyVariationWanted

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem (Space velocity)
open WantedExt.Geometry.SurfaceTangentPlaneWanted (IsSurfaceChart tangentVectors)
open Set
open scoped ContDiff RealInnerProductSpace

/-- **First variation of fixed-endpoint energy.** Let $S \subseteq \mathbb{R}^3$ be a smooth
embedded surface without boundary: every point of $S$ is $\psi(q)$ for a smooth regular chart
$\psi$ of $S$ on an open set $U \subseteq \mathbb{R}^2$ and a point $q \in U$, where $\psi$ is
smooth on $U$, maps $U$ into $S$, is a homeomorphism of $U$ onto the trace on $S$ of an open subset
of $\mathbb{R}^3$, and has linearly independent partial derivatives at every point of $U$. Let
$a < b$ and $\varepsilon > 0$ be real numbers, and let $c : \mathbb{R}^2 \to \mathbb{R}^3$, written
$(s, t) \mapsto c(s, t)$, be smooth on $(-\varepsilon, \varepsilon) \times [a, b]$, with derivatives
taken within this set, map this set into $S$, and satisfy $c(s, a) = c(0, a)$ and
$c(s, b) = c(0, b)$ for every $s \in (-\varepsilon, \varepsilon)$. Write $V(t)$ for the derivative
of $s \mapsto c(s, t)$ at $s = 0$, $\partial_t c(s, t)$ for the derivative of $t \mapsto c(s, t)$,
and $c_0''(t)$ for the derivative at $t$ of $t \mapsto \partial_t c(0, t)$; a derivative is taken to
be $0$ where it does not exist, which, for $s \in (-\varepsilon, \varepsilon)$ and $t \in [a, b]$,
happens at most at $t = a$ and $t = b$ and does not change the integrals below.

Then $V(t)$ is a tangent vector of $S$ at $c(0, t)$ for every $t \in [a, b]$: it is the velocity
$r'(t_0)$ of a smooth curve $r : \mathbb{R} \to \mathbb{R}^3$ with $r(t_0) = c(0, t)$ that stays in
$S$ on an open interval around $t_0$. Moreover $V(a) = V(b) = 0$, and the energy

$$E(s) = \frac{1}{2} \int_a^b \lvert \partial_t c(s, t) \rvert^2 \, dt$$

of the path $t \mapsto c(s, t)$, with the Euclidean norm, has the derivative

$$E'(0) = -\int_a^b \langle c_0''(t), V(t) \rangle \, dt$$

at $s = 0$, where $\langle \cdot, \cdot \rangle$ is the Euclidean inner product.

Source: as stated on the repository page
[First variation of fixed-endpoint energy](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/embedded-surface-geodesics/fixed-endpoint-energy-variation.md),
which credits J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, ETH Zürich
lecture notes, 12 January 2011 version, §§2.2.3–2.2.4, pp. 91–93, proof of Theorem 2.17, first
displayed energy variation (not read; unverified). -/
public theorem_wanted energy_firstVariation {S : Set Space} {a b ε : ℝ} {c : ℝ × ℝ → Space}
    (_hS : ∀ p ∈ S, ∃ (ψ : ℝ × ℝ → Space) (U : Set (ℝ × ℝ)) (q : ℝ × ℝ),
      IsSurfaceChart S ψ U ∧ q ∈ U ∧ ψ q = p)
    (_hab : a < b) (_hε : 0 < ε)
    (_hc : ContDiffOn ℝ ∞ c (Ioo (-ε) ε ×ˢ Icc a b))
    (_hcS : MapsTo c (Ioo (-ε) ε ×ˢ Icc a b) S)
    (_ha : ∀ s ∈ Ioo (-ε) ε, c (s, a) = c (0, a))
    (_hb : ∀ s ∈ Ioo (-ε) ε, c (s, b) = c (0, b)) :
    let V : ℝ → Space := fun t => velocity (fun s => c (s, t)) 0
    (∀ t ∈ Icc a b, V t ∈ tangentVectors S (c (0, t))) ∧ V a = 0 ∧ V b = 0 ∧
      HasDerivAt (fun s => (1 / 2 : ℝ) * ∫ t in a..b, ‖velocity (fun t => c (s, t)) t‖ ^ 2)
        (-∫ t in a..b, ⟪velocity (velocity fun t => c (0, t)) t, V t⟫) 0

end WantedExt.Geometry.SurfaceEnergyVariationWanted
