/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Data.Nat.Log
public import CSLibExt.Algorithms.Lean.Geometry.DivideAndConquerUpperHull

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Divide-and-conquer upper hull.** Write $\mathrm{Orient}(p, q, r)$ for twice the signed area
of the triangle $p, q, r$, positive when $p, q, r$ make a counterclockwise (left) turn. The
running-time model charges one unit per orientation test and per point or hull vertex visited,
$n \lceil \log_2 n \rceil$ for the initial sort of $n$ points, and $n$ for each split.

(1) Let $L$ and $R$ be lists of points of $\mathbb{R}^2$, every $x$-coordinate in $L$ smaller than
every $x$-coordinate in $R$, with distinct $x$-coordinates and no three of their points on a
line, and let $H_l$ and $H_r$ be upper hull chains of $L$ and $R$. The upper-tangent search starts
from the rightmost vertex $p'$ of $H_l$ and the leftmost vertex $p''$ of $H_r$ and repeats, until
neither moves, the two walks: advance $p''$ while $\mathrm{Orient}(p', p'', q'') \ge 0$ for its
successor $q''$, then retreat $p'$ while $\mathrm{Orient}(p'', p', q') \le 0$ for its
predecessor $q'$. The final $p'$ and $p''$ satisfy $\mathrm{Orient}(p', p'', q'') < 0$ for the
successor $q''$ of $p''$ and $\mathrm{Orient}(p'', p', q') > 0$ for the predecessor $q'$ of $p'$,
whenever these exist; every point of $L$ and $R$ lies on or below the line $p'p''$; the vertices
of $H_l$ up to $p'$ followed by the vertices of $H_r$ from $p''$ form an upper hull chain of $L$
and $R$ together; the search uses at most $4(|H_l| + |H_r|)$ orientation tests and the merge
takes at most $6(|H_l| + |H_r|)$ time.

(2) Let $P$ be a nonempty list of $n$ points of $\mathbb{R}^2$ with distinct $x$-coordinates and no
three on a line. The algorithm sorts $P$ by $x$-coordinate; on at most three points it uses brute
force, otherwise it splits after the first $\lfloor n/2 \rfloor$ points, recurses on both halves
and merges the two chains as in (1). It returns an upper hull chain of $P$ using at most
$4 n \lceil \log_2 n \rceil + n$ orientation tests, and its running time is at most
$8 n \lceil \log_2 n \rceil + 8 n$.

(3) On the empty input it returns the empty chain with no orientation test, in running time $0$.

(4) A nonempty list of at most two points with strictly increasing $x$-coordinates is an upper
hull chain of itself.

(5) For a list of $n \ge 4$ points with strictly increasing $x$-coordinates and no three on a
line, the two halves have $\lfloor n/2 \rfloor$ and $n - \lfloor n/2 \rfloor$ points, and the
running time of the recursion on the list is at most the sum of its running times on the two
halves plus $7n$.

Sources: D. M. Mount, CMSC 754: Computational Geometry, Spring 2020, Lecture 2, "Convex Hull
by Divide-and-Conquer" and "Computing the upper tangent",
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. The source
does not prove the explicit bounds in (1), (2) and (5), which are for the running-time model
above, nor (3) and (4). -/
theorem_wanted divideAndConquerUpperHull :
    (∀ (L R Hl Hr : List (ℝ × ℝ)),
      (∀ p ∈ L, ∀ q ∈ R, p.1 < q.1) →
      ((L ++ R).map Prod.fst).Nodup →
      (∀ a ∈ L ++ R, ∀ b ∈ L ++ R, ∀ c ∈ L ++ R,
        a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) →
      IsUpperHull L Hl →
      IsUpperHull R Hr →
      let (i, j, t) := upperTangent Hl Hr
      ∃ p' p'' : ℝ × ℝ,
        Hl[i]? = some p' ∧
        Hr[j]? = some p'' ∧
        (∀ q'', Hr[j + 1]? = some q'' → planarTurn p' p'' q'' < 0) ∧
        (∀ q', 0 < i → Hl[i - 1]? = some q' → 0 < planarTurn p'' p' q') ∧
        (∀ p ∈ L ++ R, planarTurn p' p'' p ≤ 0) ∧
        (mergeUpperHulls Hl Hr).1 = Hl.take (i + 1) ++ Hr.drop j ∧
        IsUpperHull (L ++ R) (mergeUpperHulls Hl Hr).1 ∧
        t ≤ 4 * (Hl.length + Hr.length) ∧
        mergeUpperHullsTime Hl Hr ≤ 6 * (Hl.length + Hr.length)) ∧
    (∀ ps : List (ℝ × ℝ),
      ps ≠ [] →
      (ps.map Prod.fst).Nodup →
      (∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) →
      let (H, c) := dcUpperHull ps
      IsUpperHull ps H ∧ c ≤ 4 * ps.length * Nat.clog 2 ps.length + ps.length) ∧
    (dcUpperHull [] = ([], 0) ∧ dcUpperHullTime [] = 0) ∧
    (∀ ps : List (ℝ × ℝ),
      ps ≠ [] →
      ps.length ≤ 2 →
      ps.Pairwise (fun p q => p.1 < q.1) →
      IsUpperHull ps ps) ∧
    (∀ ps : List (ℝ × ℝ),
      ps.Pairwise (fun p q => p.1 < q.1) →
      (∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) →
      4 ≤ ps.length →
      let n := ps.length
      let L := ps.take (n / 2)
      let R := ps.drop (n / 2)
      L.length = n / 2 ∧ R.length = n - n / 2 ∧
      dcUpperHullRecTime ps ≤ dcUpperHullRecTime L + dcUpperHullRecTime R + 7 * n) ∧
    ∀ ps : List (ℝ × ℝ),
      ps ≠ [] →
      (ps.map Prod.fst).Nodup →
      (∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → planarTurn a b c ≠ 0) →
      dcUpperHullTime ps ≤ 8 * ps.length * Nat.clog 2 ps.length + 8 * ps.length

end Cslib.Algorithms.Lean.Geometry
