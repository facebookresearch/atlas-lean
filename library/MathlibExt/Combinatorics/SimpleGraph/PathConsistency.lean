/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Data.Finset.Sym
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Path consistency of edge-weighted graphs

Let $d$ be a length on the unordered pairs of vertices. An edge $\{u, v\}$ of a graph $H$ is
*$k$-consistent* when every path of $H$ from $u$ to $v$ with at most $k$ edges has length at
least $d(\{u, v\})$, and $H$ is $k$-consistent when all its edges are. Given a graph $G$ and a
reward $r$ on its edges, the Consistent-$k$-Paths problem of Duggal et al. asks for a set $S$ of
edges of $G$ of greatest total reward whose graph is $k$-consistent.

## Main definitions

* `walkLength`: the sum of the lengths of the edges of a walk;
* `IsConsistentEdge`, `IsPathConsistent`: $k$-consistent edges and graphs;
* `IsConsistentEdgeSet`, `IsMaxRewardConsistent`: feasible and optimal edge sets of
  Consistent-$k$-Paths;
* `IsViolatedTriangle`: a triangle of $G$ in which one edge is longer than the sum of the other
  two;
* `apexJoin`, `apexWeight`: a graph with one new vertex joined to every vertex, and the
  weight that is $1$ on the new edges and a constant $c$ on the old ones.

## Main results

* `IsPathConsistent.mono_length`, `IsPathConsistent.mono_graph`: consistency for larger $k$
  implies consistency for smaller $k$, and it passes to subgraphs;
* `isPathConsistent_card_sub_one_iff`: on a finite vertex type $V$, consistency for
  $k = |V| - 1$ is consistency for every $k$;
* `isPathConsistent_two_iff`: $2$-consistency says that no triangle of the graph violates the
  triangle inequality;
* `isConsistentEdgeSet_two_iff`: a set $S$ of edges of $G$ is $2$-consistent exactly when every
  violated triangle of $G$ has an edge outside $S$;
* `IsViolatedTriangle.adj`, `IsViolatedTriangle.mem_edgeSet`: the vertices of a violated
  triangle are pairwise adjacent, so its three pairs are edges of $G$;
* `card_edges_of_isViolatedTriangle`: a violated triangle has exactly three edges;
* `exists_isConsistentEdgeSet_apexJoin_iff`: for $k \ge 2$ and $c \ge 1$, the apex join of $G$
  with lengths $3$ and $1$ and rewards $c$ and $1$ has a $k$-consistent edge set of reward at
  least $c |E(G)| + \ell$ exactly when $G$ has an independent set of at least $\ell$ vertices
  (the reduction of Theorem 1 and Corollary 1 of Duggal et al.).

## References

* G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford, *Resolving
  spatial inconsistencies in chromosome conformation measurements*, Algorithms for Molecular
  Biology 8 (2013), 8, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033: section
  "Problem definition" (Problem 1, Eq. (1), Definitions 1 and 2), section "NP-Hardness of
  Consistent-k-Paths" (Theorem 1, Corollary 1 and their proofs) and section "Algorithms",
  subsection "A set-cover-based algorithm".
-/

open Finset SimpleGraph

namespace MathlibExt.Combinatorics.SimpleGraph.PathConsistency

@[expose] public section

variable {V : Type*}

/-- **Weighted length of a walk.** For a length $d$ on the unordered pairs of vertices and a walk
$p$ of a graph, the sum of $d(e)$ over the edges $e$ of $p$, an edge traversed several times being
counted each time; the walk of length zero has weighted length $0$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", the sum
$\sum_{e' \in P_e^k} d(e')$ in Eq. (1). -/
def walkLength {G : _root_.SimpleGraph V} (d : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.edges.map d).sum

/-- **Consistent edge.** Let $H$ be a graph, $d$ a length on the unordered pairs of vertices,
$k$ a natural number and $u$, $v$ vertices. The pair $\{u, v\}$ is $k$-consistent in $H$ when
every path of $H$ from $u$ to $v$ with at most $k$ edges has weighted length at least
$d(\{u, v\})$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1, Eq. (1) and the
definition of a $k$-consistent edge after it. -/
def IsConsistentEdge (H : _root_.SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ) (u v : V) : Prop :=
  ∀ p : H.Walk u v, p.IsPath → p.length ≤ k → d s(u, v) ≤ walkLength d p

/-- **Path-consistent graph.** For a graph $H$, a length $d$ on the unordered pairs of vertices
and a natural number $k$, the graph is $k$-consistent when every edge $\{u, v\}$ of $H$ is
$k$-consistent in $H$: every path of $H$ from $u$ to $v$ with at most $k$ edges has weighted
length at least $d(\{u, v\})$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1 and Eq. (1). -/
def IsPathConsistent (H : _root_.SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, H.Adj u v → IsConsistentEdge H d k u v

/-- **Consistent edge set.** For a graph $G$, a length $d$ on the unordered pairs of vertices
and a natural number $k$, a finite set $S$ of unordered pairs is a $k$-consistent edge set of
$G$ when every member of $S$ is an edge of $G$ and the graph with edge set $S$ is
$k$-consistent: for every $\{u, v\} \in S$, every path from $u$ to $v$ with at most $k$ edges,
all in $S$, has weighted length at least $d(\{u, v\})$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1 and Eq. (1). -/
def IsConsistentEdgeSet (G : _root_.SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ)
    (S : Finset (Sym2 V)) : Prop :=
  (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ IsPathConsistent (fromEdgeSet (S : Set (Sym2 V))) d k

/-- **Optimal edge set of Consistent-$k$-Paths.** For a graph $G$, a length $d$ and a reward $r$
on the unordered pairs of vertices and a natural number $k$, a finite set $S$ of unordered pairs
is optimal when it is a $k$-consistent edge set of $G$ and
$\sum_{e \in T} r(e) \le \sum_{e \in S} r(e)$ for every $k$-consistent edge set $T$ of $G$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1 (Consistent-k-Paths). -/
def IsMaxRewardConsistent (G : _root_.SimpleGraph V) (d r : Sym2 V → ℝ) (k : ℕ)
    (S : Finset (Sym2 V)) : Prop :=
  IsConsistentEdgeSet G d k S ∧
    ∀ T, IsConsistentEdgeSet G d k T → ∑ e ∈ T, r e ≤ ∑ e ∈ S, r e

/-- **Violated triangle.** For a graph $G$ and a length $d$ on the unordered pairs of vertices, a
finite set $t$ of vertices is a violated triangle when $t = \{u, v, w\}$ for vertices $u$, $v$,
$w$ that are pairwise adjacent in $G$ and satisfy
$d(\{u, w\}) + d(\{w, v\}) < d(\{u, v\})$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
(the set $\bar\Delta$ of violated triangles). -/
def IsViolatedTriangle [DecidableEq V] (G : _root_.SimpleGraph V) (d : Sym2 V → ℝ)
    (t : Finset V) : Prop :=
  ∃ u v w, t = {u, v, w} ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj w v ∧
    d s(u, w) + d s(w, v) < d s(u, v)

/-- **Apex join.** For a graph $G$ on $V$, the graph on $V$ together with one new vertex
`none` (the vertex type is `Option V`, with `some v` standing for $v$), in which `some v` and
`some w` are adjacent when $v$ and $w$ are adjacent in $G$, `none` is adjacent to every `some v`,
and `none` is not adjacent to itself.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", proof of Theorem 1
(the graph $H = (V \cup \{u\}, E \cup E')$). -/
def apexJoin (G : _root_.SimpleGraph V) : _root_.SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some v, some w => G.Adj v w
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact trivial
    · exact trivial
    · exact G.adj_symm h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact G.irrefl h⟩

/-- **Apex weight.** For a real number $c$, the function on unordered pairs of `Option V` with
value $1$ on every pair that contains `none` and value $c$ on every pair `{some v, some w}`.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", proof of Theorem 1
($d(e) = r(e) = 3$ on $E$ and $d(e) = r(e) = 1$ on $E'$) and proof of Corollary 1 ($r(e) = 1$
on $E$). -/
def apexWeight (c : ℝ) : Sym2 (Option V) → ℝ :=
  Sym2.lift ⟨fun a b => if a.isNone || b.isNone then 1 else c, fun a b => by
    dsimp only
    rw [Bool.or_comm]⟩

/-! ### Basic facts -/

section Basic

variable {V : Type*}

@[simp]
private theorem walkLength_nil {G : _root_.SimpleGraph V} (d : Sym2 V → ℝ) (u : V) :
    walkLength d (Walk.nil : G.Walk u u) = 0 := by
  simp [walkLength]

@[simp]
private theorem walkLength_cons {G : _root_.SimpleGraph V} (d : Sym2 V → ℝ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkLength d (Walk.cons h p) = d s(u, v) + walkLength d p := by
  simp [walkLength]

@[simp]
private theorem apexJoin_adj_some_some (G : _root_.SimpleGraph V) (v w : V) :
    (apexJoin G).Adj (some v) (some w) ↔ G.Adj v w :=
  Iff.rfl

@[simp]
private theorem apexJoin_adj_none_some (G : _root_.SimpleGraph V) (v : V) :
    (apexJoin G).Adj none (some v) :=
  trivial

@[simp]
private theorem apexJoin_adj_some_none (G : _root_.SimpleGraph V) (v : V) :
    (apexJoin G).Adj (some v) none :=
  trivial

@[simp]
private theorem not_apexJoin_adj_none_none (G : _root_.SimpleGraph V) :
    ¬ (apexJoin G).Adj none none :=
  id

@[simp]
private theorem apexWeight_some_some (c : ℝ) (v w : V) : apexWeight c s(some v, some w) = c := by
  simp [apexWeight]

@[simp]
private theorem apexWeight_none_left (c : ℝ) (b : Option V) : apexWeight c s(none, b) = 1 := by
  simp [apexWeight]

@[simp]
private theorem apexWeight_none_right (c : ℝ) (a : Option V) : apexWeight c s(a, none) = 1 := by
  simp [apexWeight]

/-- **Consistency for fewer edges.** Let $H$ be a graph, $d$ a length on the unordered pairs of
vertices and $k' \le k$ natural numbers. If $H$ is $k$-consistent, then $H$ is $k'$-consistent.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition" (the strictness of the condition
varies with $k$). -/
theorem IsPathConsistent.mono_length {H : _root_.SimpleGraph V} {d : Sym2 V → ℝ} {k k' : ℕ}
    (h : IsPathConsistent H d k) (hk : k' ≤ k) : IsPathConsistent H d k' :=
  fun _ _ huv p hp hlen => h huv p hp (hlen.trans hk)

/-- **Consistency passes to subgraphs.** Let $H' \le H$ be graphs on the same vertices, $d$ a
length on the unordered pairs of vertices and $k$ a natural number. If $H$ is $k$-consistent,
then $H'$ is $k$-consistent.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1 and Eq. (1). -/
theorem IsPathConsistent.mono_graph {H H' : _root_.SimpleGraph V} {d : Sym2 V → ℝ} {k : ℕ}
    (h : IsPathConsistent H d k) (hle : H' ≤ H) : IsPathConsistent H' d k := by
  intro u v huv p hp hlen
  have hp' : (p.mapLe hle).IsPath := by
    rw [Walk.isPath_def, Walk.support_mapLe_eq_support]
    exact (Walk.isPath_def _).mp hp
  have := h (hle huv) (p.mapLe hle) hp' (by rwa [Walk.length_mapLe])
  simpa [walkLength, Walk.edges_mapLe_eq_edges] using this

/-- **Consistency for every number of edges** (Duggal et al., Definition 2). Let $V$ be a finite
vertex type with $|V|$ elements, $H$ a graph on $V$ and $d$ a length on the unordered pairs of
vertices. Then $H$ is $(|V| - 1)$-consistent exactly when $H$ is $k$-consistent for every
natural number $k$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Definition 2 (ConsP). -/
theorem isPathConsistent_card_sub_one_iff [Fintype V] {H : _root_.SimpleGraph V}
    {d : Sym2 V → ℝ} :
    IsPathConsistent H d (Fintype.card V - 1) ↔ ∀ k, IsPathConsistent H d k := by
  refine ⟨fun h k u v huv p hp _ => h huv p hp ?_, fun h => h _⟩
  have := hp.length_lt
  omega

/-- **Two-consistency is the triangle inequality** (Duggal et al., Definition 1). Let $H$ be a
graph and $d$ a length on the unordered pairs of vertices. Then $H$ is $2$-consistent exactly
when $d(\{u, v\}) \le d(\{u, w\}) + d(\{w, v\})$ for all vertices $u$, $v$, $w$ that are
pairwise adjacent in $H$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Definition 1 (ConsT). -/
theorem isPathConsistent_two_iff {H : _root_.SimpleGraph V} {d : Sym2 V → ℝ} :
    IsPathConsistent H d 2 ↔
      ∀ u v w, H.Adj u v → H.Adj u w → H.Adj w v → d s(u, v) ≤ d s(u, w) + d s(w, v) := by
  constructor
  · intro h u v w huv huw hwv
    have hp : (Walk.cons huw (Walk.cons hwv Walk.nil)).IsPath := by
      rw [Walk.isPath_def]
      simp [H.ne_of_adj huw, H.ne_of_adj huv, H.ne_of_adj hwv]
    have := h huv _ hp (by simp)
    simpa using this
  · intro h u v huv p hp hlen
    cases p with
    | nil => exact absurd huv (H.irrefl)
    | cons h1 p1 =>
      cases p1 with
      | nil => simp
      | cons h2 p2 =>
        cases p2 with
        | nil => simpa using h _ _ _ huv h1 h2
        | cons h3 p3 =>
          simp only [Walk.length_cons] at hlen
          omega

end Basic

/-! ### Violated triangles and the set-cover formulation of ConsT -/

section Triangles

variable {V : Type*} [DecidableEq V]

/-- **Two vertices of a violated triangle are adjacent.** Let $G$ be a graph, $d$ a length on the
unordered pairs of vertices and $t$ a violated triangle of $G$. Then any two distinct vertices of
$t$ are adjacent in $G$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
(the violated triangles in $G$). -/
theorem IsViolatedTriangle.adj {G : _root_.SimpleGraph V} {d : Sym2 V → ℝ} {t : Finset V}
    (ht : IsViolatedTriangle G d t) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) :
    G.Adj a b := by
  obtain ⟨u, v, w, rfl, huv, huw, hwv, -⟩ := ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact huv
    | exact huv.symm
    | exact huw
    | exact huw.symm
    | exact hwv
    | exact hwv.symm

/-- **Edges of a violated triangle are edges of the graph.** Let $G$ be a graph, $d$ a length on
the unordered pairs of vertices and $t$ a violated triangle of $G$. Then every unordered pair of
two distinct vertices of $t$ is an edge of $G$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
(the sets $S_{uv}$ for the edges $\{u, v\} \in E$). -/
theorem IsViolatedTriangle.mem_edgeSet {G : _root_.SimpleGraph V} {d : Sym2 V → ℝ}
    {t : Finset V} (ht : IsViolatedTriangle G d t) {e : Sym2 V} (he : e ∈ t.sym2)
    (hed : ¬ e.IsDiag) : e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | mk a b =>
    rw [Finset.mk_mem_sym2_iff] at he
    exact ht.adj he.1 he.2 (by simpa using hed)

/-- **Two-consistent edge sets hit every violated triangle** (Duggal et al., set-cover-based
algorithm). Let $G$ be a graph, $d$ a length on the unordered pairs of vertices and $S$ a finite
set of edges of $G$. Then $S$ is a $2$-consistent edge set of $G$ exactly when every violated
triangle $t$ of $G$ has an edge outside $S$: some unordered pair $e$ of two distinct vertices
of $t$ with $e \notin S$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
(removing the edges of a set cover of $\bar\Delta$ resolves all violated triangles). -/
theorem isConsistentEdgeSet_two_iff {G : _root_.SimpleGraph V} {d : Sym2 V → ℝ}
    {S : Finset (Sym2 V)} (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) :
    IsConsistentEdgeSet G d 2 S ↔
      ∀ t, IsViolatedTriangle G d t → ∃ e ∈ t.sym2, ¬ e.IsDiag ∧ e ∉ S := by
  constructor
  · rintro ⟨-, hc⟩ t ⟨u, v, w, rfl, huv, huw, hwv, hlt⟩
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have mem : ∀ a b, a ∈ ({u, v, w} : Finset V) → b ∈ ({u, v, w} : Finset V) → a ≠ b →
        (fromEdgeSet (S : Set (Sym2 V))).Adj a b := fun a b ha hb hab =>
      (fromEdgeSet_adj _).mpr ⟨hno s(a, b) (Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩)
        (by simpa using hab), hab⟩
    have h1 := mem u v (by simp) (by simp) (G.ne_of_adj huv)
    have h2 := mem u w (by simp) (by simp) (G.ne_of_adj huw)
    have h3 := mem w v (by simp) (by simp) (G.ne_of_adj hwv)
    have := isPathConsistent_two_iff.mp hc u v w h1 h2 h3
    linarith
  · intro h
    refine ⟨hS, isPathConsistent_two_iff.mpr fun u v w huv huw hwv => ?_⟩
    rw [fromEdgeSet_adj] at huv huw hwv
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨e, he, hed, heS⟩ := h {u, v, w} ⟨u, v, w, rfl, hS huv.1, hS huw.1, hS hwv.1, hlt⟩
    induction e using Sym2.ind with
    | mk a b =>
      rw [Finset.mk_mem_sym2_iff] at he
      have hab : a ≠ b := by simpa using hed
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      obtain ⟨ha, hb⟩ := he
      have huvS := huv.1
      have huwS := huw.1
      have hwvS := hwv.1
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact hab rfl
        | exact heS huvS
        | exact heS (by rw [Sym2.eq_swap]; exact huvS)
        | exact heS huwS
        | exact heS (by rw [Sym2.eq_swap]; exact huwS)
        | exact heS hwvS
        | exact heS (by rw [Sym2.eq_swap]; exact hwvS)

/-- **A violated triangle has three edges** (Duggal et al., set-cover-based algorithm). Let $G$
be a graph, $d$ a length on the unordered pairs of vertices and $t$ a violated triangle of $G$.
Then exactly three unordered pairs of distinct vertices lie in $t$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
(each violated triangle belongs to the sets of its three edges). -/
theorem card_edges_of_isViolatedTriangle {G : _root_.SimpleGraph V} {d : Sym2 V → ℝ}
    {t : Finset V} (ht : IsViolatedTriangle G d t) :
    (t.sym2.filter fun e => ¬ e.IsDiag).card = 3 := by
  obtain ⟨u, v, w, rfl, huv, huw, hwv, -⟩ := ht
  have nuv := G.ne_of_adj huv
  have nuw := G.ne_of_adj huw
  have nwv := G.ne_of_adj hwv
  have heq : ({u, v, w} : Finset V).sym2.filter (fun e => ¬ e.IsDiag) =
      {s(u, v), s(u, w), s(w, v)} := by
    ext e
    induction e using Sym2.ind with
    | mk a b =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_insert,
        Finset.mem_singleton, Sym2.mk_isDiag_iff]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          simp_all [Sym2.eq_swap]
      · rintro (h | h | h) <;> rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [eq_comm]
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton, Sym2.eq_iff]
    tauto
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    tauto

end Triangles

/-! ### The reduction from independent sets -/

section Apex

variable {V : Type*}

private theorem one_le_apexWeight_three (e : Sym2 (Option V)) : 1 ≤ apexWeight 3 e := by
  induction e using Sym2.ind with
  | mk a b => cases a <;> cases b <;> norm_num

private theorem length_le_walkLength {H : _root_.SimpleGraph (Option V)} {a b : Option V}
    (p : H.Walk a b) : (p.length : ℝ) ≤ walkLength (apexWeight 3) p := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one, walkLength_cons]
    linarith [one_le_apexWeight_three s(x, y)]

private theorem map_some_ne_spoke (e : Sym2 V) (v : V) : Sym2.map some e ≠ s(none, some v) := by
  induction e using Sym2.ind with
  | mk a b => simp

private theorem map_some_eq_iff (e : Sym2 V) (v w : V) :
    Sym2.map some e = s(some v, some w) ↔ e = s(v, w) := by
  induction e using Sym2.ind with
  | mk a b => simp

private theorem apexWeight_map_some (c : ℝ) (e : Sym2 V) :
    apexWeight c (Sym2.map some e) = c := by
  induction e using Sym2.ind with
  | mk a b => simp

private theorem sum_apexWeight_union [DecidableEq V] (c : ℝ) (O : Finset (Sym2 V))
    (s : Finset V) :
    ∑ e ∈ O.image (Sym2.map some) ∪ s.image (fun v => s(none, some v)), apexWeight c e =
      c * O.card + s.card := by
  rw [Finset.sum_union, Finset.sum_image, Finset.sum_image]
  · simp only [apexWeight_map_some, apexWeight_none_left, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    ring
  · intro v _ w _ h
    simpa [Sym2.eq_iff] using h
  · intro e _ e' _ h
    exact Sym2.map.injective (Option.some_injective V) h
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp he'
    exact map_some_ne_spoke e₀ v hv.symm

private theorem exists_indepSet_subset [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (J : Finset V) :
    ∃ I ⊆ J, G.IsIndepSet (I : Set V) ∧
      J.card ≤ I.card + (G.edgeFinset.filter (· ∈ J.sym2)).card := by
  induction J using Finset.strongInduction with
  | H J ih =>
    by_cases hJ : G.IsIndepSet (J : Set V)
    · exact ⟨J, subset_rfl, hJ, Nat.le_add_right _ _⟩
    · have : ∃ v ∈ J, ∃ w ∈ J, v ≠ w ∧ G.Adj v w := by
        by_contra hne
        apply hJ
        intro v hv w hw hvw hadj
        exact hne ⟨v, hv, w, hw, hvw, hadj⟩
      obtain ⟨v, hv, w, hw, hvw, hadj⟩ := this
      obtain ⟨I, hIJ, hI, hcard⟩ := ih (J.erase v) (Finset.erase_ssubset hv)
      refine ⟨I, hIJ.trans (Finset.erase_subset _ _), hI, ?_⟩
      have hsub : G.edgeFinset.filter (· ∈ (J.erase v).sym2) ⊂
          G.edgeFinset.filter (· ∈ J.sym2) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨s(v, w), ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Finset.mk_mem_sym2_iff]
            exact ⟨hadj, hv, hw⟩
          · simp
        · intro e he
          simp only [Finset.mem_filter] at he ⊢
          exact ⟨he.1, Finset.sym2_mono (Finset.erase_subset _ _) he.2⟩
      have h1 := Finset.card_lt_card hsub
      have h2 := Finset.card_erase_of_mem hv
      have h3 := Finset.card_pos.mpr ⟨v, hv⟩
      omega

/-- **Consistent filterings of the apex join** (Duggal et al., Theorem 1 and Corollary 1). Let
$G$ be a graph on a finite vertex type $V$ with edge set $E(G)$, let $k \ge 2$ be a natural
number, let $c \ge 1$ be a real number and let $\ell$ be a natural number. In the apex join of
$G$ (one new vertex joined to every vertex), give the edges of $G$ length $3$ and reward $c$, and
the new edges length $1$ and reward $1$. Then some $k$-consistent edge set of the apex join has
total reward at least $c |E(G)| + \ell$ exactly when $G$ has an independent set of at least
$\ell$ vertices.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", proof of
Theorem 1 ($c = 3$) and proof of Corollary 1 ($c = 1$). -/
theorem exists_isConsistentEdgeSet_apexJoin_iff [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 1 ≤ c) (ℓ : ℕ) :
    (∃ S : Finset (Sym2 (Option V)), IsConsistentEdgeSet (apexJoin G) (apexWeight 3) k S ∧
        c * G.edgeFinset.card + ℓ ≤ ∑ e ∈ S, apexWeight c e) ↔
      ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ ℓ ≤ s.card := by
  classical
  constructor
  · rintro ⟨S, ⟨hsub, hcons⟩, hrew⟩
    set J : Finset V := univ.filter fun v => s(none, some v) ∈ S with hJ
    set O : Finset (Sym2 V) := G.edgeFinset.filter fun e => Sym2.map some e ∈ S with hO
    set M : Finset (Sym2 V) := G.edgeFinset.filter (· ∈ J.sym2) with hM
    have hSeq : S = O.image (Sym2.map some) ∪ J.image (fun v => s(none, some v)) := by
      ext e
      constructor
      · intro he
        have hadj := hsub he
        induction e using Sym2.ind with
        | mk a b =>
          rw [mem_edgeSet] at hadj
          cases a with
          | none =>
            cases b with
            | none => exact absurd hadj (not_apexJoin_adj_none_none G)
            | some w =>
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, by simpa [hJ] using he,
                rfl⟩)
          | some v =>
            cases b with
            | none =>
              refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, ?_, Sym2.eq_swap⟩)
              simpa [hJ, Sym2.eq_swap] using he
            | some w =>
              refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(v, w), ?_, ?_⟩)
              · simpa [hO] using ⟨hadj, he⟩
              · simp
      · intro he
        rcases Finset.mem_union.mp he with he | he
        · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
          exact (Finset.mem_filter.mp he₀).2
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
          exact (Finset.mem_filter.mp hv).2
    -- Two spokes and the edge between their ends never lie in `S` together.
    have hdisj : Disjoint O M := by
      rw [Finset.disjoint_left]
      intro e heO heM
      induction e using Sym2.ind with
      | mk v w =>
        have hvw : G.Adj v w := by simpa using (Finset.mem_filter.mp heO).1
        have hS : s(some v, some w) ∈ S := by simpa using (Finset.mem_filter.mp heO).2
        have hJvw := Finset.mk_mem_sym2_iff.mp (Finset.mem_filter.mp heM).2
        have hv : s(none, some v) ∈ S := (Finset.mem_filter.mp hJvw.1).2
        have hw : s(none, some w) ∈ S := (Finset.mem_filter.mp hJvw.2).2
        have a1 : (fromEdgeSet (S : Set (Sym2 (Option V)))).Adj (some v) none :=
          (fromEdgeSet_adj _).mpr ⟨by rw [Sym2.eq_swap]; exact hv, by simp⟩
        have a2 : (fromEdgeSet (S : Set (Sym2 (Option V)))).Adj none (some w) :=
          (fromEdgeSet_adj _).mpr ⟨hw, by simp⟩
        have a3 : (fromEdgeSet (S : Set (Sym2 (Option V)))).Adj (some v) (some w) :=
          (fromEdgeSet_adj _).mpr ⟨hS, by simpa using G.ne_of_adj hvw⟩
        have hp : (Walk.cons a1 (Walk.cons a2 Walk.nil)).IsPath := by
          rw [Walk.isPath_def]
          simp [G.ne_of_adj hvw]
        have := hcons a3 _ hp (by simpa using hk)
        simp only [walkLength_cons, walkLength_nil, apexWeight_some_some, apexWeight_none_left,
          apexWeight_none_right] at this
        norm_num at this
    have hOM : (O.card : ℝ) + M.card ≤ G.edgeFinset.card := by
      have h := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) : O ∪ M ⊆ G.edgeFinset)
      rw [Finset.card_union_of_disjoint hdisj] at h
      exact_mod_cast h
    obtain ⟨I, -, hI, hIcard⟩ := exists_indepSet_subset G J
    refine ⟨I, hI, ?_⟩
    have hrew' : c * G.edgeFinset.card + ℓ ≤ c * O.card + J.card := by
      rw [hSeq, sum_apexWeight_union] at hrew
      exact hrew
    have hJ' : (J.card : ℝ) ≤ I.card + M.card := by exact_mod_cast hIcard
    have hc0 : (0 : ℝ) ≤ c := by linarith
    have hMc : (M.card : ℝ) ≤ c * M.card := by nlinarith [Nat.cast_nonneg (α := ℝ) M.card]
    have hOc : c * (O.card : ℝ) + c * M.card ≤ c * G.edgeFinset.card := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hOM hc0
    have : (ℓ : ℝ) ≤ I.card := by linarith
    exact_mod_cast this
  · rintro ⟨s, hs, hℓ⟩
    set S : Finset (Sym2 (Option V)) :=
      G.edgeFinset.image (Sym2.map some) ∪ s.image (fun v => s(none, some v)) with hSdef
    have spoke_mem : ∀ v, s(none, some v) ∈ S → v ∈ s := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨e₀, -, he₀⟩ := Finset.mem_image.mp h
        exact absurd he₀ (map_some_ne_spoke e₀ v)
      · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
        have : w = v := by simpa [Sym2.eq_iff] using hwv
        exact this ▸ hw
    have edge_mem : ∀ v w, s(some v, some w) ∈ S → G.Adj v w := by
      intro v w h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨e₀, he₀, he⟩ := Finset.mem_image.mp h
        rw [map_some_eq_iff] at he
        subst he
        simpa using he₀
      · obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h
        simp at hu
    refine ⟨S, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h | h
      · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h
        induction e₀ using Sym2.ind with
        | mk a b => simpa using he₀
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h
        simp
    · intro a b hab p hp _
      have hne : a ≠ b := ((fromEdgeSet_adj _).mp hab).2
      have habS : s(a, b) ∈ S := ((fromEdgeSet_adj _).mp hab).1
      have hlen := length_le_walkLength p
      have hpos : 1 ≤ p.length := by
        rcases Nat.eq_zero_or_pos p.length with h | h
        · exact absurd (Walk.eq_of_length_eq_zero h) hne
        · exact h
      have hpos' : (1 : ℝ) ≤ p.length := by exact_mod_cast hpos
      cases a with
      | none => simp only [apexWeight_none_left]; linarith
      | some v =>
        cases b with
        | none => simp only [apexWeight_none_right]; linarith
        | some w =>
          simp only [apexWeight_some_some]
          have hvw := edge_mem v w habS
          by_cases h3 : 3 ≤ p.length
          · have : (3 : ℝ) ≤ p.length := by exact_mod_cast h3
            linarith
          · cases p with
            | nil => exact absurd rfl hne
            | @cons _ x _ h1 p1 =>
              cases p1 with
              | nil => simp
              | cons h2 p2 =>
                cases p2 with
                | nil =>
                  cases x with
                  | none =>
                    have hv := spoke_mem v (by
                      rw [Sym2.eq_swap]; exact ((fromEdgeSet_adj _).mp h1).1)
                    have hw := spoke_mem w ((fromEdgeSet_adj _).mp h2).1
                    exact absurd hvw (hs hv hw (G.ne_of_adj hvw))
                  | some y => norm_num
                | cons h3' p3 =>
                  simp only [Walk.length_cons] at h3
                  omega
    · rw [hSdef, sum_apexWeight_union]
      have : (ℓ : ℝ) ≤ s.card := by exact_mod_cast hℓ
      linarith

end Apex

end

end MathlibExt.Combinatorics.SimpleGraph.PathConsistency
