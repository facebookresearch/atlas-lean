/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Geometry.SzemerediTrotter.IncidenceBound

/-!
# The Szemerédi–Trotter theorem

The number of incidences between `m` points and `n` lines in the Euclidean plane is
`O (m ^ (2 / 3) * n ^ (2 / 3) + m + n)`.

The proof goes through straight-line drawings of the incidence graph: the crossing lower bound
`cr(G) ≥ |E| ^ 3 / (64 |V| ^ 2)` for graphs with at least `4 |V|` edges is derived from the sparse
edge bound for crossing-free edge sets, as in Székely's proof, and the incidence graph of `m` points
and `n` lines has at most `n ^ 2` crossings. See `MathlibExt/Geometry/SzemerediTrotter/`.

## Main result

* `szemerediTrotter`: the incidence bound.

## References

* E. Szemerédi and W. T. Trotter, *Extremal problems in discrete geometry*, Combinatorica 3
  (1983), 381–392.
* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combinatorics,
  Probability and Computing 6 (1997), 353–358.
-/

@[expose] public section

namespace MathlibExt.Geometry.SzemerediTrotter

open Classical in
/-- **The Szemerédi–Trotter theorem.** There is an absolute constant `C` such that for every finite
set `P` of points and every finite set `L` of lines in the Euclidean plane, the number of pairs
`(p, ℓ)` with `p ∈ P`, `ℓ ∈ L` and `p ∈ ℓ` is at most
`C * (|P| ^ (2 / 3) * |L| ^ (2 / 3) + |P| + |L|)`.

Each line is given as the affine span of two distinct points. -/
theorem szemerediTrotter :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2)))
        (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
        (∀ ℓ ∈ L, ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2), p₁ ≠ p₂ ∧ ℓ = line[ℝ, p₁, p₂]) →
        (((P ×ˢ L).filter fun x => x.1 ∈ x.2).card : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (L.card : ℝ)) :=
  IncidenceAlgebra.szemerediTrotter_plane

end MathlibExt.Geometry.SzemerediTrotter
