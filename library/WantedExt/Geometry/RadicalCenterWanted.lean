/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import MathlibExt.Geometry.Euclidean.RadicalAxis

/-!
# Radical center theorem

The target describes the intersections of the three radical axes of three planar circles.
-/

namespace EuclideanGeometry.Sphere

/-- **Radical center theorem.** Let three circles in a two-dimensional real inner product space
have pairwise distinct centers and positive radii. For each pair, the radical axis is the set of
points of equal power, where power is squared distance to the center minus squared radius.
If the centers are not collinear, exactly one point belongs to all three axes. If the centers
are collinear, the axes are either pairwise disjoint or all equal. Positivity restricts the
statement to ordinary circles even though the power formula allows signed radii.

Source: [K. S. Kedlaya, *Geometry Unbound* (17 January 2006, Theorem 6.2.1 and Corollary
6.2.2)][kedlaya2006geometry] (not read; unverified);
[R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and
the Circle* (1929, §46, pp. 32–33)][johnson1929modern] (not read; unverified);
[Y. Zhao, *Power of a point* (Trinity Training 2011, Theorem 3)][zhao2011power]
(not read; unverified); [*Radical axis*](https://en.wikipedia.org/wiki/Radical_axis), Wikipedia,
section Radical center of three circles (not read; unverified). -/
theorem_wanted radicalCenter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (_hdim : Module.finrank ℝ E = 2) (s t u : Sphere E)
    (_hst : s.center ≠ t.center) (_htu : t.center ≠ u.center) (_hus : u.center ≠ s.center)
    (_hs : 0 < s.radius) (_ht : 0 < t.radius) (_hu : 0 < u.radius) :
    let L₁₂ : Set E := radicalAxis s t
    let L₂₃ : Set E := radicalAxis t u
    let L₃₁ : Set E := radicalAxis u s
    (¬ Collinear ℝ {s.center, t.center, u.center} →
      ∃! x : E, x ∈ L₁₂ ∧ x ∈ L₂₃ ∧ x ∈ L₃₁) ∧
    (Collinear ℝ {s.center, t.center, u.center} →
      (Disjoint L₁₂ L₂₃ ∧ Disjoint L₂₃ L₃₁ ∧ Disjoint L₃₁ L₁₂) ∨
      (L₁₂ = L₂₃ ∧ L₂₃ = L₃₁))

end EuclideanGeometry.Sphere
