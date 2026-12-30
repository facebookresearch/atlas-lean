/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Sym.Sym2
public import MathlibExt.Geometry.ProperCrossingConflictGraph
public import MathlibExt.Geometry.TwoD

@[expose] public section

namespace WantedExt.Geometry.PlanePartitionStarExtensionWanted

/-- **Extending a plane partition by stars preserves its saving.** Let $P$ be a finite set of $n$
points in the Euclidean plane with no three collinear, and let $S \subseteq P$ have $b$ points. Let
$p$ be an integer with $1 \leq p \leq b$. If the complete geometric graph on $S$ (all straight
segments between distinct points of $S$) can be partitioned into at most $b-p$ plane subgraphs (sets
of segments with no two properly crossing in their interiors), then the complete geometric graph on
$P$ can be partitioned into at most $n-p$ plane subgraphs. Moreover, any such partition of $S$ can
be kept unchanged on $S$, with all new edges (those not between two points of $S$) receiving new
colors, and each new color class can be chosen to be a plane star: all its segments share a common
endpoint in $P$.

A proper coloring of the proper-crossing conflict graph is exactly a partition into plane subgraphs,
so planarity of each part follows from the coloring being proper. General position is taken as no
three collinear, which is what proper crossings and star planarity need; no hypothesis on
concircularities is used. The bound $p \leq b$ makes $b-p$ and $n-p$ the true integer differences
(when $p > b$ the integer claim is vacuous since a number of parts is always nonnegative).

Sources: A. Dumitrescu and J. Pach, Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs, GD 2024, §2, p. 9:3, Lemma 6, https://doi.org/10.4230/LIPIcs.GD.2024.9. -/
public theorem_wanted planePartitionStarExtension
    (P S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hSP : S ⊆ P)
    (n b p : ℕ)
    (hn : P.card = n)
    (hb : S.card = b)
    (hp1 : 1 ≤ p)
    (hpb : p ≤ b)
    (hP : EuclideanGeometry.NonTrilinear (↑P : Set (EuclideanSpace ℝ (Fin 2))))
    (cS : (MathlibExt.Geometry.ProperCrossingConflictGraphWanted.properCrossingConflictGraph
      S (EuclideanGeometry.NonTrilinear.subset hSP hP)).val.Coloring ℕ)
    (hS : ∀ v, cS v < b - p) :
    ∃ cP : (MathlibExt.Geometry.ProperCrossingConflictGraphWanted.properCrossingConflictGraph
      P hP).val.Coloring ℕ,
      (∀ v, cP v < n - p) ∧
      (∀ (a b : EuclideanSpace ℝ (Fin 2)) (haS : a ∈ S) (hbS : b ∈ S) (hne : a ≠ b),
        cP ⟨Sym2.mk a b, a, b, hSP haS, hSP hbS, hne, rfl⟩ =
        cS ⟨Sym2.mk a b, a, b, haS, hbS, hne, rfl⟩) ∧
      (∀ (v), (¬∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ v.val = Sym2.mk a b) → b - p ≤ cP v) ∧
      (∀ (k : ℕ), b - p ≤ k → k < n - p →
        ∃ (c : EuclideanSpace ℝ (Fin 2)), c ∈ P ∧ ∀ (v), cP v = k → c ∈ v.val)

end WantedExt.Geometry.PlanePartitionStarExtensionWanted
