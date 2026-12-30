/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Basic
public import CSLibExt.Algorithms.Lean.Matrix.Multiply
public import Mathlib.Algebra.Tropical.Basic

import Batteries.Data.Vector.Lemmas
import all CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Internal.Paths
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Min-plus extension of shortest paths

The existing increasing `i-j-k` matrix accumulator implements CLRS, fourth
edition, Section 23.1, EXTEND-SHORTEST-PATHS on min-plus tropical scalars.
An arbitrary incoming accumulator is retained; the source caller initializes
it to tropical zero, whose underlying value is infinity.

Retained Lean was authored by Codex at Adam Kiezun's explicit selection.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloydWarshall

/-- **Shortest path weight with at most $r$ edges.** Let $w$ be an $n \times n$ matrix of
weights in $\mathbb{Z} \cup \{\infty\}$ on the vertices $\{0, \dots, n-1\}$, let $r$ be a natural
number, let $i$ and $j$ be vertices, and let $d \in \mathbb{Z} \cup \{\infty\}$. A weighted path
from $i$ to $j$ is a nonempty list $p$ of vertices that starts at $i$, ends at $j$ and has finite
weight on each pair of consecutive vertices; its number of edges is its length minus one, and its
weight $w(p)$ is the sum of the weights of its edges. Then $d$ is the shortest weight of a path
from $i$ to $j$ with at most $r$ edges when $d \le w(p)$ for every weighted path $p$ from $i$ to
$j$ with at most $r$ edges, and either $d = \infty$ or $d = w(p)$ for some weighted path $p$ from
$i$ to $j$ with at most $r$ edges.

Paths may repeat vertices; no absence-of-negative-cycles hypothesis is needed. -/
@[expose] public def IsEdgeBoundedShortestPathWeight {n : Nat}
    (weight : Matrix (Fin n) (Fin n) (WithTop Int))
    (r : Nat) (i j : Fin n) (distance : WithTop Int) : Prop :=
  (∀ path, IsWeightedPath weight i j path → path.length - 1 ≤ r →
    distance ≤ pathWeight weight path) ∧
  (distance = ⊤ ∨ ∃ path, IsWeightedPath weight i j path ∧
    path.length - 1 ≤ r ∧ pathWeight weight path = distance)

/-- **Characterization of the shortest path weight with at most $r$ edges.** Let $w$ be an
$n \times n$ matrix of weights in $\mathbb{Z} \cup \{\infty\}$ on the vertices
$\{0, \dots, n-1\}$, let $r$ be a natural number, let $i$ and $j$ be vertices, and let
$d \in \mathbb{Z} \cup \{\infty\}$. For a weighted path $p$, write $w(p)$ for its weight. Then $d$
is the shortest weight of a path from $i$ to $j$ with at most $r$ edges if and only if
$d \le w(p)$ for every weighted path $p$ from $i$ to $j$ with at most $r$ edges, and either
$d = \infty$ or $d = w(p)$ for some weighted path $p$ from $i$ to $j$ with at most $r$ edges. -/
public theorem isEdgeBoundedShortestPathWeight_iff {n : Nat}
    (weight : Matrix (Fin n) (Fin n) (WithTop Int))
    (r : Nat) (i j : Fin n) (distance : WithTop Int) :
    IsEdgeBoundedShortestPathWeight weight r i j distance ↔
      (∀ path, IsWeightedPath weight i j path → path.length - 1 ≤ r →
        distance ≤ pathWeight weight path) ∧
      (distance = ⊤ ∨ ∃ path, IsWeightedPath weight i j path ∧
        path.length - 1 ≤ r ∧ pathWeight weight path = distance) := by
  rfl

private lemma edgeBounded_inf_add {n r : Nat}
    (weight previous : Matrix (Fin n) (Fin n) (WithTop Int))
    (hdiagonal : ∀ j : Fin n, weight j j = 0)
    (hprevious : ∀ i j : Fin n,
      IsEdgeBoundedShortestPathWeight weight r i j (previous i j))
    (i j : Fin n) :
    IsEdgeBoundedShortestPathWeight weight (r + 1) i j
      (Finset.univ.inf fun k : Fin n => previous i k + weight k j) := by
  have weight_snoc {k : Fin n} {p : List (Fin n)}
      (hp : IsWeightedPath weight i k p) (he : weight k j ≠ ⊤) :
      pathWeight weight (p ++ [j]) = pathWeight weight p + weight k j := by
    simpa [pathWeight] using
      Internal.pathWeight_append_tail weight hp (Internal.weightedPath_pair weight he)
  constructor
  · intro path hpath hbound
    have hsplit : path.dropLast ++ [j] = path := by
      rw [← hpath.getLast_eq, List.dropLast_append_getLast]
    by_cases hnil : path.dropLast = []
    · rw [hnil, List.nil_append] at hsplit
      subst path
      have hji : j = i := hpath.head_eq
      subst j
      apply Finset.inf_le_of_le (Finset.mem_univ i)
      simpa [hdiagonal i] using (hprevious i i).1 [i] List.isChainFromTo_singleton (by simp)
    · let k := path.dropLast.getLast hnil
      have hinitial : IsWeightedPath weight i k path.dropLast :=
        ⟨hpath.isChain.dropLast, hnil, (List.head_dropLast hnil).trans hpath.head_eq, rfl⟩
      have hedge : weight k j ≠ ⊤ := by
        rw [← hpath.getLast_eq]
        exact hpath.isChain.rel_getLast_dropLast hnil
      have hlen : path.dropLast.length - 1 ≤ r := by
        rw [List.length_dropLast]
        omega
      apply Finset.inf_le_of_le (Finset.mem_univ k)
      rw [← hsplit, weight_snoc hinitial hedge]
      exact add_le_add_left ((hprevious i k).1 _ hinitial hlen) _
  · by_cases htop :
        (Finset.univ.inf fun k : Fin n => previous i k + weight k j) = ⊤
    · exact Or.inl htop
    · right
      have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨i, Finset.mem_univ i⟩
      obtain ⟨k, _, hk⟩ :=
        Finset.exists_mem_eq_inf (Finset.univ : Finset (Fin n)) huniv
          (fun k : Fin n => previous i k + weight k j)
      have hsum : previous i k + weight k j ≠ ⊤ := by
        rw [← hk]
        exact htop
      obtain ⟨hpreviousFinite, hedge⟩ := WithTop.add_ne_top.mp hsum
      rcases (hprevious i k).2 with hpreviousTop |
        ⟨initial, hinitial, hinitialBound, hinitialWeight⟩
      · exact False.elim (hpreviousFinite hpreviousTop)
      · refine ⟨initial ++ [j], hinitial.snoc hedge, ?_, ?_⟩
        · have hinitialPos := hinitial.length_pos
          simp only [List.length_append, List.length_singleton]
          omega
        · rw [weight_snoc hinitial hedge, hinitialWeight]
          exact hk.symm

end Cslib.Algorithms.Lean.FloydWarshall

namespace Cslib.Algorithms.Lean.Matrix

/-- **Entries of the min-plus matrix accumulator.** Let $A$, $B$ and $C$ be $n \times n$
matrices with entries in $\mathbb{Z} \cup \{\infty\}$, viewed in the min-plus semiring. For all
$i, j \in \{0, \dots, n-1\}$, the entry $(i, j)$ of the matrix returned by the matrix
accumulator on $A$, $B$ and the accumulator $C$ equals
$\min\bigl(C_{ij}, \min_{k} (A_{ik} + B_{kj})\bigr)$, where $k$ ranges over
$\{0, \dots, n-1\}$. -/
public theorem matrixAccumulate_minPlus_apply {n : Nat}
    (A B C : _root_.Vector (_root_.Vector (MinTropical (WithTop Int)) n) n)
    (i j : Fin n) :
    MinTropical.untrop (((matrixAccumulate A B C).ret.get i).get j) =
      min (MinTropical.untrop ((C.get i).get j))
        (Finset.univ.inf fun k : Fin n =>
          MinTropical.untrop ((A.get i).get k) +
            MinTropical.untrop ((B.get k).get j)) := by
  have h := congrArg
    (fun M => MinTropical.untrop (M i j))
    (matrixAccumulate_ret A B C)
  simpa [Matrix.mul_apply, MinTropical.Finset.untrop_sum',
    Function.comp_def] using h

/-- **One min-plus multiplication extends shortest paths by one edge.** Let $A$ and $B$ be
$n \times n$ matrices with entries in $\mathbb{Z} \cup \{\infty\}$, viewed in the min-plus
semiring, and let $r$ be a natural number. Suppose that $B_{jj} = 0$ for every $j$, and that for
all $i$ and $j$ the entry $A_{ij}$ is the shortest weight of a path from $i$ to $j$ with at most
$r$ edges for the weight matrix $B$. Then for all $i$ and $j$, the entry $(i, j)$ of the matrix
returned by the matrix accumulator on $A$, $B$ and the accumulator whose entries are all $\infty$
is the shortest weight of a path from $i$ to $j$ with at most $r + 1$ edges for the weight
matrix $B$.

Paths may repeat vertices and edge weights may be negative. -/
public theorem matrixAccumulate_edgeBounded {n r : Nat}
    (A B : _root_.Vector (_root_.Vector (MinTropical (WithTop Int)) n) n)
    (hdiag : ∀ j : Fin n, MinTropical.untrop ((B.get j).get j) = 0)
    (hprevious : ∀ i j : Fin n,
      FloydWarshall.IsEdgeBoundedShortestPathWeight
        (Matrix.of fun x y => MinTropical.untrop ((B.get x).get y))
        r i j (MinTropical.untrop ((A.get i).get j)))
    (i j : Fin n) :
    FloydWarshall.IsEdgeBoundedShortestPathWeight
      (Matrix.of fun x y => MinTropical.untrop ((B.get x).get y))
      (r + 1) i j
      (MinTropical.untrop (((matrixAccumulate A B
        (Vector.replicate n (Vector.replicate n 0))).ret.get i).get j)) := by
  rw [matrixAccumulate_minPlus_apply]
  simpa [Vector.get_eq_getElem] using FloydWarshall.edgeBounded_inf_add
    (Matrix.of fun x y => MinTropical.untrop ((B.get x).get y))
    (Matrix.of fun x y => MinTropical.untrop ((A.get x).get y)) hdiag hprevious i j

end Cslib.Algorithms.Lean.Matrix
