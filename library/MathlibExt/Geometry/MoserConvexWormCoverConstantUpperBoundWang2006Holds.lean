/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverTwelve

/-!
# The convex worm cover constant is at most 0.270911861

The bound follows from the stronger `π / 12` bound for Wetzel's sector, since
`π < 3.15` gives `π / 12 < 0.270911861`.
-/

@[expose] public section

namespace MoserConvexWormCoverConstant

/-- **Proposition: the convex worm cover constant is at most 0.270911861.** A unit arc is a
continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$. The convex worm cover
constant is the infimum of the areas of the nonempty convex sets $\Omega \subseteq \mathbb{C}$
that contain, for every unit arc $\gamma$, the image of $\gamma$ under some rotation followed by
a translation. This proposition states that the convex worm cover constant is at most
$0.270911861$.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def upperBoundWang2006 : Prop := convexWormCoverConstant ≤ (270911861 : ℝ) / 1000000000

/-- **The convex worm cover constant is at most 0.270911861.** A unit arc is a continuous
curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$. The convex worm cover constant,
the infimum of the areas of the nonempty convex sets $\Omega \subseteq \mathbb{C}$ that contain,
for every unit arc $\gamma$, the image of $\gamma$ under some rotation followed by a translation,
is at most $0.270911861$.

Source: Optimization Problems, constant 13a, closed claim `upperBoundWang2006`.
-/
theorem upperBoundWang2006_holds : upperBoundWang2006 :=
  le_trans upperBoundPiOverTwelve_holds (by linarith [Real.pi_lt_d2])

end MoserConvexWormCoverConstant
