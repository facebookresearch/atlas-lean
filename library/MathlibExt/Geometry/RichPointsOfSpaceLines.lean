/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

/-!
# Rich points of a family of space lines

The incidence count defining `S_k(L)` makes sense for affine subspaces of any dimension in `ℝ³`.

## References

* [L. Guth and N. H. Katz, *On the Erdős distinct distance problem in the plane*
  (§1, Theorem 1.2 and §4, Theorem 4.5)][guth2011distinct]
-/

@[expose] public section

namespace MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

open Classical in
/-- For a finite set `L` of affine subspaces of `ℝ³` and a natural number `k`, the set of points
belonging to at least `k` distinct members of `L`. -/
def richPointSet (L : Finset (AffineSubspace ℝ E3)) (k : ℕ) : Set E3 :=
  {x | k ≤ (L.filter (fun ℓ => x ∈ ℓ)).card}

end MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

namespace WantedExt.Geometry.RichPointsOfSpaceLinesWanted

open MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

-- `hL` and `hk` restrict the statement to lines and `k ≥ 2`; `richPointSet` needs neither.
set_option linter.unusedVariables false in
open Classical in
/-- **Rich points of a family of space lines.** For a finite set `L` of lines in `ℝ³` (`IsLine`
of the shared module) and a threshold `k ≥ 2`, the set of `k`-rich points
`S_k(L) = {x ∈ ℝ³ | k ≤ |{ℓ ∈ L : x ∈ ℓ}|}`, the points lying on at least `k` distinct
members of `L`.

Source: L. Guth and N. H. Katz, _On the Erdős distinct distance problem in the plane_, §1,
Theorem 1.2 (https://arxiv.org/pdf/1011.4105v3#page=2) and §4, Theorem 4.5
(https://arxiv.org/pdf/1011.4105v3#page=21) (the set counted by the estimates). -/
@[nolint unusedArguments]
def richPoints (L : Finset (AffineSubspace ℝ E3))
    (hL : ∀ ℓ ∈ L, IsLine ℓ) (k : ℕ) (hk : 2 ≤ k) :
    { S : Set E3 // ∀ x : E3, x ∈ S ↔ k ≤ (L.filter (fun ℓ => x ∈ ℓ)).card } :=
  ⟨richPointSet L k, fun _ => Iff.rfl⟩

end WantedExt.Geometry.RichPointsOfSpaceLinesWanted
