/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Rich points of a family of space lines

The set `S_k(L)` of `k`-rich points of a finite family of lines in `ℝ³`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

@[expose] public section

namespace WantedExt.Geometry.RichPointsOfSpaceLinesWanted

open MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

open Classical in
/-- **Rich points of a family of space lines.** For a finite set `L` of lines in `ℝ³` (`IsLine`
of the shared module) and a threshold `k ≥ 2`, the set of `k`-rich points
`S_k(L) = {x ∈ ℝ³ | k ≤ |{ℓ ∈ L : x ∈ ℓ}|}`, the points lying on at least `k` distinct
members of `L`.

Source: L. Guth and N. H. Katz, _On the Erdős distinct distance problem in the plane_, §1,
Theorem 1.2 (https://arxiv.org/pdf/1011.4105v3#page=2) and §4, Theorem 4.5
(https://arxiv.org/pdf/1011.4105v3#page=21) (the set counted by the estimates). -/
public def_wanted richPoints (L : Finset (AffineSubspace ℝ E3))
    (hL : ∀ ℓ ∈ L, IsLine ℓ) (k : ℕ) (hk : 2 ≤ k) :
    { S : Set E3 // ∀ x : E3, x ∈ S ↔ k ≤ (L.filter (fun ℓ => x ∈ ℓ)).card }

end WantedExt.Geometry.RichPointsOfSpaceLinesWanted
