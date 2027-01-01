/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# The exterior boundary of a finite subset of `ℤ^d`

For a finite set `S` of points of `ℤ^d`, written `Fin d → ℤ`, the exterior boundary
`exteriorBoundary S` is the set of points outside `S` at `ℓ^∞` distance at most `1` from `S`. It
is the union of the unit cubes around the points of `S`, with `S` removed.

## Main statements

* `mem_exteriorBoundary`: a point is in the exterior boundary exactly when it is outside `S` and
  every coordinate differs by at most `1` from that of some point of `S`.
* `mem_exteriorBoundary_iff_dist`: the same with Mathlib's sup distance on `Fin d → ℤ`.

## References

* [S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems* (§7.1.4, (7.3),
  p. 326)][friedli2017statistical]
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LatticeExteriorBoundary

/-- **Exterior boundary of a finite subset of $\mathbb Z^d$.** For a finite set
$S \subseteq \mathbb Z^d$, its exterior boundary is

$$\partial_{\mathrm{ex}} S = \{ i \in S^c : d_\infty(i, S) \le 1 \},$$

the set of points outside $S$ at distance at most $1$ from $S$ for the distance
$d_\infty(i, j) = \max_k |i_k - j_k|$. It is the union over $j \in S$ of the cubes
$\prod_k \{ j_k - 1, j_k, j_k + 1 \}$, with $S$ removed.

Source: [S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems* (§7.1.4, (7.3),
p. 326)][friedli2017statistical]. -/
def exteriorBoundary {d : ℕ} (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (S.biUnion fun j => Fintype.piFinset fun k => Finset.Icc (j k - 1) (j k + 1)) \ S

theorem mem_exteriorBoundary {d : ℕ} (S : Finset (Fin d → ℤ)) (i : Fin d → ℤ) :
    i ∈ exteriorBoundary S ↔ i ∉ S ∧ ∃ j ∈ S, ∀ k, |i k - j k| ≤ 1 := by
  simp only [exteriorBoundary, Finset.mem_sdiff, Finset.mem_biUnion, Fintype.mem_piFinset,
    Finset.mem_Icc, abs_sub_le_iff]
  constructor
  · rintro ⟨⟨j, hj, h⟩, hi⟩
    exact ⟨hi, j, hj, fun k => ⟨by linarith [(h k).2], by linarith [(h k).1]⟩⟩
  · rintro ⟨hi, j, hj, h⟩
    exact ⟨⟨j, hj, fun k => ⟨by linarith [(h k).2], by linarith [(h k).1]⟩⟩, hi⟩

theorem mem_exteriorBoundary_iff_dist {d : ℕ} (S : Finset (Fin d → ℤ)) (i : Fin d → ℤ) :
    i ∈ exteriorBoundary S ↔ i ∉ S ∧ ∃ j ∈ S, dist i j ≤ 1 := by
  rw [mem_exteriorBoundary]
  simp only [dist_pi_le_iff zero_le_one, Int.dist_eq']
  norm_cast

end MathlibExt.Combinatorics.LatticeExteriorBoundary
