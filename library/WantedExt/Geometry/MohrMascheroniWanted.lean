/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Euclidean.CompassConstruction
public import MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

@[expose] public section

namespace WantedExt.Geometry.MohrMascheroniWanted

/-- **Mohr–Mascheroni theorem.** For every finite set $S$ of points in the Euclidean plane
$\mathbb{R}^2$ containing at least two distinct points, the straightedge-and-compass closure $C(S)$
equals the compass-only closure $M(S)$.

Source: Norbert Hungerbühler, *A short elementary proof of the Mohr–Mascheroni theorem*,
*The American Mathematical Monthly* 101(8) (1994), 784–787,
https://doi.org/10.1080/00029890.1994.11997027; Anton Petrunin, *Euclidean plane and its
relatives: a minimalist introduction*, Chapter 19 §F, Theorem 19.19,
https://arxiv.org/abs/1302.1630v25. -/
public theorem_wanted mohr_mascheroni (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : 2 ≤ S.card) :
    MathlibExt.Geometry.Euclidean.StraightedgeAndCompass.constructiblePoints S hS =
      {p | EuclideanGeometry.CompassConstruction.Constructible (↑S) p}

end WantedExt.Geometry.MohrMascheroniWanted
