/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Euclidean.FussTheorem

/-!
# Fuss's theorem and its converse
-/

public section

namespace EuclideanGeometry.Sphere

/-- **Fuss's theorem and its converse.** In a real Euclidean plane let two circles have radii
$R$ and $r$ and centers at distance $x$. Consider quadrilaterals with four distinct vertices
on the first circle whose diagonals meet strictly between both pairs of endpoints and whose
side lines are tangent to the second circle at points of the respective closed sides, with
$r > 0$.

The ATLAS roadmap asks for two implications. First, show that existence of such a
quadrilateral implies $x < R$, $1/(R-x)^2 + 1/(R+x)^2 = 1/r^2$,
$(R^2-x^2)^2 = 2r^2(R^2+x^2)$ and $\sqrt{2}\,r \le R$. Conversely, given $r > 0$,
$x+r < R$ and the reciprocal identity, show that such a quadrilateral exists and that
any prescribed point on the first circle can be its first vertex.

Source: [W. E. Byerly, *The In- and-Circumscribed Quadrilateral*
(pp. 123–126)][byerly1909quadrilateral] (not read; unverified) for existence;
[R. A. Johnson, *Modern Geometry* (§124, Corollary, p. 95;
§125, pp. 95–96)][johnson1929modern] (not read; unverified) for the prescribed vertex and
reciprocal identity. Credits follow the ATLAS roadmap. -/
theorem_wanted fuss_theorem_and_converse {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)] (outer inner : Sphere P) :
    let R := outer.radius
    let r := inner.radius
    let x := dist inner.center outer.center
    let relation := 1 / (R - x) ^ 2 + 1 / (R + x) ^ 2 = 1 / r ^ 2
    let vertex := fun a : P ↦ ∃ b c d p : P, Function.Injective ![a, b, c, d] ∧
      b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧ Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧
      inner.IsQuadrilateralIncircle a b c d
    let existsQuad := ∃ a ∈ outer, vertex a
    (existsQuad → x < R ∧ relation ∧ (R ^ 2 - x ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + x ^ 2) ∧
      Real.sqrt 2 * r ≤ R) ∧
    (0 < r → x + r < R → relation → existsQuad ∧ ∀ a ∈ outer, vertex a)

end EuclideanGeometry.Sphere
