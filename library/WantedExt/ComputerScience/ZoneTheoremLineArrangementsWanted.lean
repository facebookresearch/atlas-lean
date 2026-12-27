/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.LineArrangement
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.ENat

/-!
# Zone theorem for line arrangements

A line $\ell$ crosses some of the faces of a finite arrangement of lines in the plane, and these
faces make up its zone. For a simple arrangement of $n$ lines and a line $\ell$ outside it that
is parallel to none of its lines and avoids its vertices, this module states, as a wanted
theorem, that the faces of the zone of $\ell$ have at most $6n$ boundary edges in total, each
face counting its own.

## References

* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 14, pp. 87 and 89–90)][mount2020cmsc754]
* [P. K. Agarwal and M. Sharir, *Arrangements and Their Applications*
  (§5, pp. 18–19)][agarwal1998arrangements]
* [B. Chazelle, L. J. Guibas and D. T. Lee, *The power of geometric duality*
  (not read; unverified)][chazelle1985power]
* [H. Edelsbrunner, J. O'Rourke and R. Seidel, *Constructing arrangements of lines and
  hyperplanes with applications* (not read; unverified)][edelsbrunner1986constructing]
* [D. Halperin and M. Sharir, *Arrangements* (§28.4.1)
  (not read; unverified)][halperin2017arrangements]
* [Utrecht University, *Lecture 11: Arrangements and Duality*
  (slides 18–19)][uu2024arrangementsduality]
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.LineArrangement

-- The hypothesis `hℓ` follows from `hpar`, since `AffineSubspace.Parallel` is reflexive; it is kept
-- because the page states it.
/-- **Zone theorem for line arrangements.** Let $L$ be a finite, possibly empty, set of $n$ lines
in the real plane $\mathbb R^2$; here a line is a nonempty affine subspace of dimension one, and
two lines are parallel when one is a translate of the other. Assume that no two distinct lines of
$L$ are parallel and that no three pairwise distinct lines of $L$ pass through a common point. In
the arrangement $\mathcal A(L)$, a vertex is a point lying on two distinct lines of $L$, an edge
is a connected component of the set of points of a line of $L$ that are not vertices, and a face
is a connected component of the set of points of the plane that lie on no line of $L$. Let
$\ell \notin L$ be a line that is parallel to no line of $L$ and passes through no vertex of
$\mathcal A(L)$, and let the zone of $\ell$ consist of the faces of $\mathcal A(L)$ that meet
$\ell$. For a face $f$, let $e(f) \in \mathbb N \cup \{\infty\}$ be the number of edges of
$\mathcal A(L)$ contained in the boundary of $f$, that is, in the closure of $f$ minus its
interior, with $e(f) = \infty$ when there are infinitely many. Then the sum of $e(f)$ over the
faces $f$ in the zone of $\ell$, taken in $\mathbb N \cup \{\infty\}$ as the supremum of its
finite partial sums, is at most $6n$.

Source claims: D. M. Mount, *CMSC 754: Computational Geometry*, Lecture 14, p. 89, states the
Zone Theorem for every line outside $L$, with no hypothesis on the vertices it passes through, and
its proof assumes, by general position, that no line of $L$ is parallel to the given line.

Sources:
- [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 14: the standing assumptions that no
  three lines pass through a common point and no two are parallel, p. 87; the zone of a line
  outside $L$, and the Zone Theorem with its bound $6n$ on the edges of the faces of the zone,
  added up over these faces, p. 89, with its proof, pp. 89–90)][mount2020cmsc754]. The statement
  takes the edges of a face to be the edges of $\mathcal A(L)$ contained in its boundary, and counts
  them in $\mathbb N \cup \{\infty\}$; Mount uses the edges of a face without defining them, and
  treats every count as a natural number.
- [P. K. Agarwal and M. Sharir, *Arrangements and Their Applications*, survey of 14 April 1998
  (§5, pp. 18–19, and entries 102 and 147 of its references, pp. 65 and
  68)][agarwal1998arrangements], for defining a surface's zone by the full-dimensional cells that
  the surface meets, and its complexity by adding up, over these cells, the faces lying in each
  cell's closure, so that a face that bounds two cells of the zone is counted twice; and for the
  history: the survey names the 1986 paper of Edelsbrunner, O'Rourke and Seidel as the first study
  of the complexity of zones, and cites the 1985 paper of Chazelle, Guibas and Lee as well.
- [B. Chazelle, L. J. Guibas and D. T. Lee, *The power of geometric duality*, BIT 25 (1985),
  76–90 (not read; unverified)][chazelle1985power] and [H. Edelsbrunner, J. O'Rourke and
  R. Seidel, *Constructing arrangements of lines and hyperplanes with applications*, SIAM J.
  Comput. 15 (1986), 341–363 (not read; unverified)][edelsbrunner1986constructing], the early
  works on zones that Agarwal and Sharir cite.
- [D. Halperin and M. Sharir, *Arrangements*, Chapter 28 of *Handbook of Discrete and
  Computational Geometry*, 3rd ed. (§28.4.1) (not read; unverified)][halperin2017arrangements],
  for an upper bound on the complexity of a line's zone that grows linearly with the number of
  lines.
- [Utrecht University, *Lecture 11: Arrangements and Duality*, slides of the course Geometric
  Algorithms 2023–2024 (slides 18–19)][uu2024arrangementsduality], for a bound on the zone's
  complexity that is $O(m)$ when there are $m$ lines. -/
public theorem_wanted tsum_zone_boundary_edges_le (A : LineArrangement) (hA : A.IsSimple)
    (ℓ : AffineLine) (hℓ : ℓ ∉ A.lines) (hpar : ∀ m ∈ A.lines, ¬ ℓ.val.Parallel m.val)
    (hvert : ∀ p ∈ A.vertices, p ∉ ℓ.val) :
    ∑' f : {f ∈ A.faces | ((ℓ.val : Set (ℝ × ℝ)) ∩ f).Nonempty},
      {e ∈ A.edges | e ⊆ frontier (f : Set (ℝ × ℝ))}.encard ≤ 6 * A.lines.card

end Cslib.Algorithms.Lean.Geometry.LineArrangement
