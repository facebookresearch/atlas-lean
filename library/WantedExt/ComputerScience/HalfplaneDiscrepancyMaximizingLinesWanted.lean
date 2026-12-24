/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.HalfplaneDiscrepancy
public import Mathlib.Analysis.Convex.Segment

/-!
# Lines that maximize halfplane discrepancy

Let $P$ be a finite nonempty set of points in the interior of the unit square $U$. The
discrepancy of a closed halfplane is the absolute difference between the area it cuts from $U$
and the fraction of the points of $P$ that it contains. This module states, as a wanted theorem,
that the bounding line of a closed halfplane whose discrepancy equals the supremum over all
closed halfplanes either contains exactly one point of $P$, the midpoint of the segment that the
line cuts from $U$, or contains at least two points of $P$.

## References

* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 15, pp. 94–95)][mount2020cmsc754]
* [D. P. Dobkin, D. Eppstein and D. P. Mitchell, *Computing the Discrepancy with Applications to
  Supersampling Patterns* (Lemma 2, p. 364; Theorem 8, p. 370)][dobkin1996discrepancy]
* [D. P. Dobkin and D. P. Mitchell, *Random-Edge Discrepancy of Supersampling Patterns* (§5,
  pp. 4–7)][dobkin1993randomedge]
* [D. P. Dobkin and D. Eppstein, *Computing the Discrepancy* (9th ACM Symposium on Computational
  Geometry, 1993, pp. 47–52) (not read; unverified)][dobkin1993discrepancy]
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Lines that maximize halfplane discrepancy.** Let $U = [0,1]^2$ be the closed unit square in
the real plane $\mathbb R^2$, and let $P$ be a finite nonempty set of points of $\mathbb R^2$, each
in the interior of $U$. A closed halfplane is a set $\{(x, y) \in \mathbb R^2 : a x + b y \le t\}$
given by real numbers $a$, $b$, $t$ with $(a, b) \ne (0, 0)$, and its bounding line is the set
$\{(x, y) \in \mathbb R^2 : a x + b y = t\}$. For a finite set $S$, write $|S|$ for its number of
points. For a closed halfplane $g$, let $\mu(g)$ be the area of $g \cap U$, let
$\mu_P(g) = |P \cap g| / |P|$ be the fraction of the points of $P$ that lie in $g$, those on its
bounding line included, and call $|\mu(g) - \mu_P(g)|$ the discrepancy of $g$. Let $\Delta(P)$
be the supremum of the discrepancies of all closed halfplanes. Let $h$ be a closed halfplane whose
discrepancy equals $\Delta(P)$, and let $\ell$ be its bounding line. Then either $\ell$ contains
exactly one point $p$ of $P$ and there are points $u$, $v$ of $\mathbb R^2$ such that
$\ell \cap U$ is the closed segment from $u$ to $v$ and $p = (u + v)/2$, or $\ell$ contains at
least two points of $P$.

Sources:
- [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 15: the definitions of $\mu$,
  $\mu_P$, the discrepancy and $\Delta(P)$, and the Lemma on a halfplane of maximum discrepancy,
  p. 94; its proof, p. 95)][mount2020cmsc754], for the statement. Mount takes the points of $P$ in
  $U$ and, for points of $P$ on the bounding line, uses the larger of the two discrepancies obtained
  by counting them all in or all out (Remark, p. 95). This statement assumes that the points of $P$
  lie in the interior of $U$, and takes $h$ closed, so that the points of $P$ on $\ell$ count as
  points of $h$.
- [D. P. Dobkin, D. Eppstein and D. P. Mitchell, *Computing the Discrepancy with Applications to
  Supersampling Patterns* (Lemma 2, p. 364; Theorem 8, p. 370)][dobkin1996discrepancy], for the
  principle that the Lemma rests on: for a finite point set in a unit cube of any dimension, the
  volume that a halfspace of maximum discrepancy cuts from the cube is locally maximal or minimal
  among all halfspaces whose boundaries contain the points of the set on its own boundary
  (Lemma 2); and for a finite set of candidate lines in the plane (Theorem 8): the lines through
  two points of the union of the set with the four corners of the square, and four lines through
  each point of the set, with slopes given by its coordinates (condition (3) of Theorem 7). They
  state no midpoint condition.
- [D. P. Dobkin and D. P. Mitchell, *Random-Edge Discrepancy of Supersampling Patterns* (§5,
  pp. 4–7; the theorem in dual and in primal form, p. 6)][dobkin1993randomedge], for the same
  candidate lines in the plane, in an earlier paper whose venue, Graphics Interface '93, the
  journal paper above names (p. 354). It states no midpoint condition either.
- [D. P. Dobkin and D. Eppstein, *Computing the Discrepancy* (9th ACM Symposium on Computational
  Geometry, 1993, pp. 47–52) (not read; unverified)][dobkin1993discrepancy], the paper that the
  journal paper above names (p. 375) as the first report of its discrepancy algorithms. -/
public theorem_wanted halfplaneDiscrepancy_maximizing_line_types (P : Finset (ℝ × ℝ))
    (hP : P.Nonempty) (hPU : (P : Set (ℝ × ℝ)) ⊆ interior unitSquare) (h : AffineHalfplane)
    (hmax : rangeDiscrepancy P h.closedSide = halfplaneDiscrepancy P) :
    let ℓ : Set (ℝ × ℝ) := {q | h.normal.1 * q.1 + h.normal.2 * q.2 = h.offset}
    (∃ p ∈ P, ℓ ∩ (P : Set (ℝ × ℝ)) = {p} ∧
        ∃ u v : ℝ × ℝ, ℓ ∩ unitSquare = segment ℝ u v ∧ p = midpoint ℝ u v) ∨
      2 ≤ (ℓ ∩ (P : Set (ℝ × ℝ))).ncard

end Cslib.Algorithms.Lean.Geometry
