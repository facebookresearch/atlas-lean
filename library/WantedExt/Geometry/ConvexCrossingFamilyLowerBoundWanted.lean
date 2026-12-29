/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.ProperCrossingConflictGraph
public import MathlibExt.Geometry.TwoD
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

namespace WantedExt.Geometry.ConvexCrossingFamilyLowerBoundWanted

/-- **Crossing-family lower bound from convex point sets.** Let $P$ be a set of $n \ge 2$ points in
the Euclidean plane, in convex position (containing a convex $n$-gon) with no three collinear, and
let $k = \lfloor n/2 \rfloor$. Then the complete geometric graph on $P$ contains a crossing family
of size $k$: there are $k$ edges, pairwise properly crossing (pairwise adjacent in the
proper-crossing conflict graph). Hence every partition of the edges of $P$ into plane (non-crossing)
subgraphs, equivalently every proper coloring of the conflict graph, uses at least $k$ classes; and
the worst case over all $n$-point sets needs at least $k$ colors.

Sources: T. Antić, M. Balko, and B. Vogtenhuber, Crossing and Non-Crossing Families, GD 2025, §1
(https://doi.org/10.4230/LIPIcs.GD.2025.19), the crossing family of size $\lfloor n/2 \rfloor$ in
convex position; P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, Partitions of complete
geometric graphs into plane trees, Computational Geometry 34 (2006), 116–125
(https://doi.org/10.1016/j.comgeo.2005.08.006), §4 after Problem 16 and §2, proof of Lemma 4, the
lower bound on plane classes from $\lfloor n/2 \rfloor$ pairwise crossing edges; The Open Problems
Project, problem 75 (https://topp.openproblem.net/p75), the original coloring problem. -/
public theorem_wanted convex_crossing_family_lower_bound
    (n : ℕ) (hn : 2 ≤ n) :
    (∀ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (hcard : P.card = n)
      (hP : EuclideanGeometry.NonTrilinear (↑P : Set (EuclideanSpace ℝ (Fin 2))))
      (hconv : EuclideanGeometry.HasConvexNGon n (↑P : Set (EuclideanSpace ℝ (Fin 2)))),
      let G :=
        (MathlibExt.Geometry.ProperCrossingConflictGraphWanted.properCrossingConflictGraph P hP).val
      (∃ F : Finset _, F.card = n / 2 ∧ ∀ v ∈ F, ∀ w ∈ F, v ≠ w → G.Adj v w) ∧
        ∀ (m : ℕ) (C : G.Coloring (Fin m)), n / 2 ≤ m) ∧
      ∃ (Q : Finset (EuclideanSpace ℝ (Fin 2)))
        (hQ : EuclideanGeometry.NonTrilinear (↑Q : Set (EuclideanSpace ℝ (Fin 2)))),
        Q.card = n ∧
          let GQ :=
            (MathlibExt.Geometry.ProperCrossingConflictGraphWanted.properCrossingConflictGraph
              Q hQ).val
          ∀ (m : ℕ) (C : GQ.Coloring (Fin m)), n / 2 ≤ m

end WantedExt.Geometry.ConvexCrossingFamilyLowerBoundWanted
