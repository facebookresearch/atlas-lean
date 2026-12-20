/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.MovingSofaHammersley
public import MathlibExt.Geometry.MovingSofaHammersleyLower
public import MathlibExt.Geometry.MovingSofaGerverPrintedLower

/-!
# Moving sofa catalogue bounds: unproved public requests

Source: Optimization Problems, constants/41a.md, revision
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`. The full source and variant ledger
is `WantedExt/Sources/MovingSofa.md`.

These requests retain printed inequalities, not proofs or exact shape areas.
No Baek numerical upper endpoint or maximum-attainment request is introduced.
The Gerver row is only the printed lower target, not an exact Gerver optimum.
The primary texts, constructions and numerical certificate are not retained.

Proved and moved to `MathlibExt.Geometry.MovingSofaGerverPrintedLower`: `gerver_printed_lower`.
-/

open scoped ENNReal

@[expose] public section

namespace MovingSofaWanted

/-- **Kallus–Romik upper bound for the moving sofa constant.** The moving sofa constant, the
supremum of the areas of connected Lebesgue-measurable planar shapes that a continuous rigid motion
can carry through the right-angled corridor of width $1$, is at most $2.37$.

Source: catalogue line 14, Kallus-Romik (2018). Numerical certificate not retained. -/
public theorem_wanted kallus_romik_upper :
    MovingSofa.optimalArea ≤ ENNReal.ofReal ((237 : ℝ) / 100)

end MovingSofaWanted
