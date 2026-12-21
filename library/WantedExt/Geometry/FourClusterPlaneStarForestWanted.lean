/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Sym2
public import MathlibExt.Geometry.ProperCrossingConflictGraph
public import MathlibExt.Geometry.TwoD

@[expose] public section

namespace WantedExt.Geometry.FourClusterPlaneStarForestWanted

/-- **Four-cluster configuration admits a plane star-forest partition.** Let $B_1, B_2, B_3, B_4$
be pairwise disjoint sets of $m \ge 1$ points each in the Euclidean plane, with no three points of
their union $U$ collinear (the source's general-position hypothesis). Suppose every choice of
points $b_i \in B_i$ has $b_4$ strictly inside the triangle $b_1b_2b_3$, that is, in the interior
of its convex hull. Then the edges of the complete geometric graph on $U$ have a coloring with
$3m$ colors such that any two crossing edges receive different colors, i.e. the edge set partitions
into at most $3m$ plane subgraphs; crossing is adjacency in the proper-crossing conflict graph of
$U$. Moreover, each color class is the union of two vertex-disjoint stars, either of which may be
empty (so at most two), where a star is a set of edges all incident to a single center point.

Source: A. Dumitrescu and J. Pach, *Partitioning Complete Geometric Graphs on Dense Point Sets
into Plane Subgraphs*, GD 2024, §2, pp. 9:3–9:4, Lemma 7 (credited there to Pach, Saghafian and
Schnider) and Figure 1, https://doi.org/10.4230/LIPIcs.GD.2024.9. -/
public theorem_wanted fourClusterPlaneStarForestPartition
    (m : ℕ) (hm : 1 ≤ m) (B : Fin 4 → Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : ∀ i, (B i).card = m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (hU : U = B 0 ∪ B 1 ∪ B 2 ∪ B 3)
    (hNT : EuclideanGeometry.NonTrilinear (↑U : Set (EuclideanSpace ℝ (Fin 2))))
    (hinside : ∀ b₁ ∈ B 0, ∀ b₂ ∈ B 1, ∀ b₃ ∈ B 2, ∀ b₄ ∈ B 3,
      b₄ ∈ interior (convexHull ℝ ({b₁, b₂, b₃} : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ c : { e : Sym2 (EuclideanSpace ℝ (Fin 2)) //
        ∃ a b, a ∈ U ∧ b ∈ U ∧ a ≠ b ∧ e = Sym2.mk a b } → Fin (3 * m),
      (∀ v w, (MathlibExt.Geometry.ProperCrossingConflictGraphWanted.properCrossingConflictGraph
        U hNT).val.Adj v w → c v ≠ c w) ∧
      ∀ k : Fin (3 * m), ∃ S₁ S₂ : Set { e : Sym2 (EuclideanSpace ℝ (Fin 2)) //
        ∃ a b, a ∈ U ∧ b ∈ U ∧ a ≠ b ∧ e = Sym2.mk a b },
        { v | c v = k } = S₁ ∪ S₂ ∧
        (∃ c₁, ∀ v ∈ S₁, c₁ ∈ v.val) ∧
        (∃ c₂, ∀ v ∈ S₂, c₂ ∈ v.val) ∧
        ∀ v₁ ∈ S₁, ∀ v₂ ∈ S₂, ∀ x ∈ v₁.val, x ∉ v₂.val

end WantedExt.Geometry.FourClusterPlaneStarForestWanted
