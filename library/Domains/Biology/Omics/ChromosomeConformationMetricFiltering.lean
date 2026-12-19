/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.PrimalDualSetCover
public import MathlibExt.Combinatorics.SimpleGraph.PathConsistency
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
import MathlibExt.Combinatorics.Optimization.SetCoverRounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Metric filtering of chromosome conformation graphs

Chromosome conformation capture experiments (3C, 4C, Hi-C) measure how often pairs of genomic
loci are in contact. Duggal et al. turn each measured interaction into an edge $e$ of a graph on
the loci, with a length $d(e) \ge 0$ (the spatial distance inferred from the contact frequency)
and a reward $r(e) > 0$ (a confidence), and keep a subset of the interactions whose distances are
consistent with a metric before embedding the genome in three dimensions. Consistent-$k$-Paths
asks for a set $S$ of edges of greatest total reward such that, for every $e \in S$, every path
of at most $k$ edges of $S$ joining the ends of $e$ has total length at least $d(e)$ (Problem 1,
Eq. (1)); the graph-theoretic notions are
`MathlibExt.Combinatorics.SimpleGraph.PathConsistency`. ConsT is the case $k = 2$ and ConsP the
case $k = |V| - 1$ (Definitions 1 and 2).

## Main definitions

* `IsConsT`, `IsConsP`: $2$-consistency and $(|V| - 1)$-consistency of a graph;
* `consTCover`: the minimum-weight set-cover instance of ConsT, whose elements are the violated
  triangles of the graph and whose set for an unordered pair $e$ holds the violated triangles
  having $e$ as an edge, of weight $r(e)$;
* `CPInstance`, `CPInstance.WellFormed`, `CPInstance.Feasible`, `consistentPathsDec`: encoded
  instances of the threshold decision version of Consistent-$k$-Paths, where $k$ may depend on
  the number of vertices, and its language over the canonical bitstring encoding;
* `CPUnitInstance`, `consistentPathsUnitDec`: the same with every reward equal to $1$.

## Main results

* `isConsP_iff`: ConsP asks every path to be consistent;
* `covers_consTCover_iff`: removing a set $F$ of edges leaves a $2$-consistent edge set exactly
  when the sets of $F$ cover the violated triangles;
* `isMaxRewardConsistent_sdiff_iff`: keeping $E \setminus F$ is optimal for ConsT exactly when
  $F$ is a minimum-weight cover among the sets of edges;
* `card_filter_mem_family_consTCover`, `frequency_consTCover_le`: every violated triangle lies in
  exactly three of the sets;
* `exists_isMin_fractionalCover_consTCover`, `lpRounding_consTCover`: the linear relaxation of
  the cover problem has an optimal solution $x$, and removing the edges $e$ with
  $3 x_e \ge 1$ leaves a $2$-consistent edge set while removing at most $3$ times the weight of
  every cover, in particular at most $3$ times the optimal removed reward.

The NP-hardness of `consistentPathsDec` and `consistentPathsUnitDec` (Theorem 1 and
Corollary 1) is stated in `WantedExt.Biology.Omics.ChromosomeConformationMetricFilteringWanted`;
the graph-level correctness of its reduction from independent sets is
`MathlibExt.Combinatorics.SimpleGraph.PathConsistency.exists_isConsistentEdgeSet_apexJoin_iff`.

## References

* G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford, *Resolving
  spatial inconsistencies in chromosome conformation measurements*, Algorithms for Molecular
  Biology 8 (2013), 8, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033: section
  "Problem definition" (Problem 1, Eq. (1), Definitions 1 and 2), section "NP-Hardness of
  Consistent-k-Paths" (Theorem 1 and Corollary 1) and section "Algorithms", subsection
  "A set-cover-based algorithm".
* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press (2011), §1.2, p. 18, and §1.3, Lemma 1.5 and Theorem 1.6, pp. 19–20.
-/

open Finset MathlibExt.Combinatorics.SimpleGraph.PathConsistency
  Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover

namespace Domains.Biology.Omics.ChromosomeConformationMetricFiltering

@[expose] public section

/-! ### ConsT and ConsP -/

section Model

variable {V : Type*}

/-- **ConsT.** For a graph $H$ and a length $d$ on the unordered pairs of vertices, $H$ satisfies
ConsT when it is $2$-consistent: for every edge $\{u, v\}$ of $H$, every path of $H$ from $u$ to
$v$ with at most two edges has weighted length at least $d(\{u, v\})$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Definition 1 (ConsT). -/
def IsConsT (H : SimpleGraph V) (d : Sym2 V → ℝ) : Prop :=
  IsPathConsistent H d 2

/-- **ConsP.** For a graph $H$ on a finite vertex type $V$ with $|V|$ elements and a length $d$
on the unordered pairs of vertices, $H$ satisfies ConsP when it is $(|V| - 1)$-consistent: for
every edge $\{u, v\}$ of $H$, every path of $H$ from $u$ to $v$ with at most $|V| - 1$ edges has
weighted length at least $d(\{u, v\})$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Definition 2 (ConsP). -/
def IsConsP [Fintype V] (H : SimpleGraph V) (d : Sym2 V → ℝ) : Prop :=
  IsPathConsistent H d (Fintype.card V - 1)

/-- **ConsT is the triangle inequality** (Duggal et al., Definition 1). Let $H$ be a graph and $d$
a length on the unordered pairs of vertices. Then $H$ satisfies ConsT exactly when
$d(\{u, v\}) \le d(\{u, w\}) + d(\{w, v\})$ for all vertices $u$, $v$, $w$ that are pairwise
adjacent in $H$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Definition 1 ("every triangle must
satisfy inequality (1)"). -/
theorem isConsT_iff {H : SimpleGraph V} {d : Sym2 V → ℝ} :
    IsConsT H d ↔
      ∀ u v w, H.Adj u v → H.Adj u w → H.Adj w v → d s(u, v) ≤ d s(u, w) + d s(w, v) :=
  isPathConsistent_two_iff

/-- **ConsP asks every path to be consistent** (Duggal et al., Definition 2). Let $H$ be a graph
on a finite vertex type and $d$ a length on the unordered pairs of vertices. Then $H$ satisfies
ConsP exactly when $H$ is $k$-consistent for every natural number $k$: for every edge
$\{u, v\}$ of $H$, every path of $H$ from $u$ to $v$ has weighted length at least
$d(\{u, v\})$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Definition 2 ("all paths are
consistent"). -/
theorem isConsP_iff [Fintype V] {H : SimpleGraph V} {d : Sym2 V → ℝ} :
    IsConsP H d ↔ ∀ k, IsPathConsistent H d k :=
  isPathConsistent_card_sub_one_iff

/-- **ConsP implies ConsT** (Duggal et al., section "Problem definition"). Let $H$ be a graph on
a finite vertex type and $d$ a length on the unordered pairs of vertices. If $H$ satisfies ConsP,
then $H$ satisfies ConsT.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition" (ConsP is the strictest and ConsT the
most lenient condition). -/
theorem IsConsP.isConsT [Fintype V] {H : SimpleGraph V} {d : Sym2 V → ℝ} (h : IsConsP H d) :
    IsConsT H d :=
  isConsP_iff.mp h 2

end Model

/-! ### ConsT as a set-cover problem -/

section SetCover

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Finite type of violated triangles.** For a graph $G$ on a finite vertex type and a length $d$
on the unordered pairs of vertices, the finite sets of vertices that are violated triangles of $G$
form a finite type; whether a set is a violated triangle is decided classically, so the instance
is noncomputable.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
(the set $\bar\Delta$ of violated triangles). -/
noncomputable instance instFintypeViolatedTriangle (G : SimpleGraph V) (d : Sym2 V → ℝ) :
    Fintype {t : Finset V // IsViolatedTriangle G d t} := by
  classical
  exact Subtype.fintype _

/-- **The set-cover instance of ConsT.** For a graph $G$ on a finite vertex type and a length $d$
and a reward $r$ on the unordered pairs of vertices, the weighted set-cover instance whose
elements are the violated triangles $t$ of $G$, with one set for every unordered pair $e$ of
vertices: the violated triangles $t$ such that $e$ consists of two distinct vertices of $t$, of
weight $r(e)$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
(the sets $S_{uv}$ with costs $c(S_{uv}) = r(\{u, v\})$). -/
noncomputable def consTCover (G : SimpleGraph V) (d r : Sym2 V → ℝ) :
    Problem {t : Finset V // IsViolatedTriangle G d t} (Sym2 V) where
  family e := univ.filter fun t => e ∈ t.1.sym2 ∧ ¬ e.IsDiag
  weight := r

variable {G : SimpleGraph V} {d r : Sym2 V → ℝ}

/-- **Sets of the ConsT cover** (Duggal et al., set-cover-based algorithm). Let $G$ be a graph on a
finite vertex type, $d$ and $r$ a length and a reward on the unordered pairs of vertices, $e$ an
unordered pair and $t$ a violated triangle of $G$. Then $t$ lies in the set of $e$ exactly when
$e$ consists of two distinct vertices of $t$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
($S_{uv}$ is the set of violated triangles containing $\{u, v\}$). -/
theorem mem_family_consTCover {e : Sym2 V} {t : {t : Finset V // IsViolatedTriangle G d t}} :
    t ∈ (consTCover G d r).family e ↔ e ∈ t.1.sym2 ∧ ¬ e.IsDiag := by
  simp [consTCover]

/-- **Covers are the consistent filterings** (Duggal et al., set-cover-based algorithm). Let $G$
be a graph on a finite vertex type with edge set $E$, let $d$ and $r$ be a length and a reward on
the unordered pairs of vertices and let $F$ be a finite set of unordered pairs. Then the sets of
the ConsT cover indexed by $F$ cover every violated triangle of $G$ exactly when $E \setminus F$
is a $2$-consistent edge set of $G$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
("Removing the edges corresponding to each chosen subset $S_{uv}$ will resolve all of the
violated triangles"). -/
theorem covers_consTCover_iff [DecidableRel G.Adj] (F : Finset (Sym2 V)) :
    (consTCover G d r).Covers F ↔ IsConsistentEdgeSet G d 2 (G.edgeFinset \ F) := by
  have hS : ((G.edgeFinset \ F : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    simpa using (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1
  rw [isConsistentEdgeSet_two_iff hS]
  constructor
  · intro h t ht
    obtain ⟨e, heF, het⟩ := h ⟨t, ht⟩
    rw [mem_family_consTCover] at het
    exact ⟨e, het.1, het.2, fun hmem => (Finset.mem_sdiff.mp hmem).2 heF⟩
  · rintro h ⟨t, ht⟩
    obtain ⟨e, het, hed, heS⟩ := h t ht
    refine ⟨e, ?_, mem_family_consTCover.mpr ⟨het, hed⟩⟩
    by_contra heF
    exact heS (Finset.mem_sdiff.mpr ⟨by simpa using ht.mem_edgeSet het hed, heF⟩)

/-- **Weight of a ConsT cover** (Duggal et al., set-cover-based algorithm). Let $G$ be a graph on
a finite vertex type, $d$ and $r$ a length and a reward on the unordered pairs of vertices and
$F$ a finite set of unordered pairs. Then the weight of the sets indexed by $F$ is
$\sum_{e \in F} r(e)$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
($c(S_{uv}) = r(\{u, v\})$). -/
theorem cost_consTCover (F : Finset (Sym2 V)) : (consTCover G d r).cost F = ∑ e ∈ F, r e :=
  rfl

/-- **Kept reward and removed reward** (Duggal et al., set-cover-based algorithm). Let $G$ be a
graph on a finite vertex type with edge set $E$, let $d$ be a length and $r$ a reward on the
unordered pairs of vertices and let $F \subseteq E$. Then $E \setminus F$ is an optimal edge set
of ConsT (a $2$-consistent edge set of greatest reward) exactly when the sets of the ConsT cover
indexed by $F$ cover the violated triangles and their weight is at most the weight of every
$F' \subseteq E$ whose sets cover the violated triangles.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
("removing the lowest weight set of edges that restores consistency, and therefore maximizes the
weight of the remaining graph"). -/
theorem isMaxRewardConsistent_sdiff_iff [DecidableRel G.Adj] {F : Finset (Sym2 V)}
    (hF : F ⊆ G.edgeFinset) :
    IsMaxRewardConsistent G d r 2 (G.edgeFinset \ F) ↔
      (consTCover G d r).Covers F ∧
        ∀ F' ⊆ G.edgeFinset, (consTCover G d r).Covers F' →
          (consTCover G d r).cost F ≤ (consTCover G d r).cost F' := by
  have hsum : ∀ F' ⊆ G.edgeFinset,
      ∑ e ∈ G.edgeFinset \ F', r e = ∑ e ∈ G.edgeFinset, r e - (consTCover G d r).cost F' :=
    fun F' hF' => by rw [cost_consTCover, Finset.sum_sdiff_eq_sub hF']
  constructor
  · rintro ⟨hcons, hmax⟩
    refine ⟨(covers_consTCover_iff F).mpr hcons, fun F' hF' hcov => ?_⟩
    have := hmax _ ((covers_consTCover_iff F').mp hcov)
    rw [hsum F' hF', hsum F hF] at this
    linarith
  · rintro ⟨hcov, hmin⟩
    refine ⟨(covers_consTCover_iff F).mp hcov, fun T hT => ?_⟩
    have hTE : T ⊆ G.edgeFinset := fun e he => by simpa using hT.1 (Finset.mem_coe.mpr he)
    have hT' : G.edgeFinset \ (G.edgeFinset \ T) = T := Finset.sdiff_sdiff_eq_self hTE
    have hcov' : (consTCover G d r).Covers (G.edgeFinset \ T) :=
      (covers_consTCover_iff _).mpr (hT'.symm ▸ hT)
    have := hmin _ Finset.sdiff_subset hcov'
    have h1 := hsum _ (Finset.sdiff_subset (s := G.edgeFinset) (t := T))
    rw [hT'] at h1
    rw [h1, hsum F hF]
    linarith

/-- **Each violated triangle lies in three sets** (Duggal et al., set-cover-based algorithm). Let
$G$ be a graph on a finite vertex type, $d$ and $r$ a length and a reward on the unordered pairs
of vertices and $t$ a violated triangle of $G$. Then exactly three sets of the ConsT cover contain
$t$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
("each violated triangle belongs to at most 3 sets of the collection $C$"). -/
theorem card_filter_mem_family_consTCover (t : {t : Finset V // IsViolatedTriangle G d t}) :
    (univ.filter fun e => t ∈ (consTCover G d r).family e).card = 3 := by
  have : (univ.filter fun e => t ∈ (consTCover G d r).family e) =
      t.1.sym2.filter fun e => ¬ e.IsDiag := by
    ext e
    simp [mem_family_consTCover]
  rw [this]
  exact card_edges_of_isViolatedTriangle t.2

/-- **Frequency of the ConsT cover** (Duggal et al., set-cover-based algorithm). Let $G$ be a graph
on a finite vertex type and $d$ and $r$ a length and a reward on the unordered pairs of vertices.
Then no violated triangle of $G$ lies in more than three sets of the ConsT cover.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
("each violated triangle belongs to at most 3 sets of the collection $C$"). -/
theorem frequency_consTCover_le : (consTCover G d r).frequency ≤ 3 :=
  Finset.sup_le fun t _ => (card_filter_mem_family_consTCover t).le

private theorem exists_mem_family_consTCover (t : {t : Finset V // IsViolatedTriangle G d t}) :
    ∃ e, t ∈ (consTCover G d r).family e := by
  obtain ⟨u, v, w, ht, huv, -, -, -⟩ := t.2
  refine ⟨s(u, v), mem_family_consTCover.mpr ⟨?_, by simpa using G.ne_of_adj huv⟩⟩
  rw [ht, Finset.mk_mem_sym2_iff]
  simp

/-- **Optimal fractional cover for ConsT** (Williamson–Shmoys, relaxation (1.2)). Let $G$ be a
graph on a finite vertex type, $d$ a length on the unordered pairs of vertices and $r$ a reward
with $r(e) \ge 0$ for every unordered pair $e$. Then the linear relaxation of the ConsT cover has
an optimal solution: a fractional cover $x$ whose weight $\sum_e r(e) x_e$ is at most the weight
of every fractional cover, and therefore equals the infimum of these weights.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press (2011), §1.2, the linear program (1.2), p. 18; G. Duggal, R. Patro, E. Sefer,
H. Wang, D. Filippova, S. Khuller and C. Kingsford, "Resolving spatial inconsistencies in
chromosome conformation measurements", Algorithms for Molecular Biology 8 (2013), 8, section
"Algorithms", subsection "A set-cover-based algorithm" ("an LP relaxation"). -/
theorem exists_isMin_fractionalCover_consTCover (hr : ∀ e, 0 ≤ r e) :
    ∃ x : Sym2 V → ℝ, (consTCover G d r).FractionalCover x ∧
      (∀ y, (consTCover G d r).FractionalCover y → ∑ e, r e * x e ≤ ∑ e, r e * y e) ∧
      ∑ e, r e * x e = (consTCover G d r).relaxationValue := by
  obtain ⟨x, hx, hmin⟩ :=
    MathlibExt.Combinatorics.Optimization.SetCoverRounding.exists_isMinOn_fractionalCover
      (consTCover G d r).family r hr exists_mem_family_consTCover
  refine ⟨x, hx, fun y hy => hmin y hy.1 hy.2, ?_⟩
  have hleast : IsLeast {v | ∃ y : Sym2 V → ℝ, (consTCover G d r).FractionalCover y ∧
      v = ∑ j, (consTCover G d r).weight j * y j} (∑ e, r e * x e) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    exact hmin y hy.1 hy.2
  exact hleast.csInf_eq.symm

open Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover in
/-- **LP rounding for ConsT is a $3$-approximation** (Duggal et al., set-cover-based algorithm).
Let $G$ be a graph on a finite vertex type with edge set $E$, let $d$ be a length on the unordered
pairs of vertices and let $r$ be a reward with $r(e) \ge 0$ for every unordered pair $e$. Let $x$
be an optimal solution of the linear relaxation of the ConsT cover: a fractional cover whose
weight $\sum_e r(e) x_e$ is at most the weight of every fractional cover. Let $I$ be the set of
unordered pairs $e$ with $3 x_e \ge 1$. Then the sets indexed by $I$ cover the violated
triangles, $E \setminus I$ is a $2$-consistent edge set of $G$, the weight
$\sum_{e \in I} r(e)$ is at most $3 \sum_{e \in F} r(e)$ for every $F$ whose sets cover the
violated triangles, and it is at most $3$ times the infimum of the weights of covers.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Algorithms", subsection "A set-cover-based algorithm"
("a solution to this Set-Cover instance with a cost no more than 3 times OPT"); D. P. Williamson
and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press (2011),
§1.3, Lemma 1.5 and Theorem 1.6, pp. 19–20. -/
theorem lpRounding_consTCover [DecidableRel G.Adj] (hr : ∀ e, 0 ≤ r e) {x : Sym2 V → ℝ}
    (hx : (consTCover G d r).FractionalCover x)
    (hmin : ∀ y, (consTCover G d r).FractionalCover y → ∑ e, r e * x e ≤ ∑ e, r e * y e) :
    (consTCover G d r).Covers (univ.filter fun e => 1 ≤ 3 * x e) ∧
      IsConsistentEdgeSet G d 2 (G.edgeFinset \ univ.filter fun e => 1 ≤ 3 * x e) ∧
      (∀ F, (consTCover G d r).Covers F →
        (consTCover G d r).cost (univ.filter fun e => 1 ≤ 3 * x e) ≤
          3 * (consTCover G d r).cost F) ∧
      (consTCover G d r).cost (univ.filter fun e => 1 ≤ 3 * x e) ≤
        3 * (consTCover G d r).optimum := by
  -- The cover is the vertex cover of the hypergraph whose edges are the sets `A t` of pairs
  -- whose set contains the violated triangle `t`; each edge has three vertices.
  set A : {t : Finset V // IsViolatedTriangle G d t} → Finset (Sym2 V) :=
    fun t => univ.filter fun e => t ∈ (consTCover G d r).family e with hA
  set E : Finset (Finset (Sym2 V)) := univ.image A with hE
  have hcovE : ∀ F : Finset (Sym2 V), (consTCover G d r).Covers F ↔ IsVertexCover E F := by
    intro F
    constructor
    · intro h e he
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j, hjF, hj⟩ := h t
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hjF⟩
    · intro h t
      obtain ⟨j, hj, hjF⟩ := h (A t) (Finset.mem_image_of_mem A (Finset.mem_univ t))
      exact ⟨j, hjF, (Finset.mem_filter.mp hj).2⟩
  -- Capping `x` at `1` gives an optimal fractional cover of the hypergraph.
  set x' : Sym2 V → ℝ := fun e => min (x e) 1 with hx'
  have hfrac : IsFractionalCover E x' := by
    refine ⟨fun e => ⟨le_min (hx.1 e) zero_le_one, min_le_right _ _⟩, ?_⟩
    intro e he
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
    by_cases h : ∃ j ∈ A t, 1 ≤ x j
    · obtain ⟨j, hj, hxj⟩ := h
      calc (1 : ℝ) = x' j := (min_eq_right hxj).symm
        _ ≤ ∑ i ∈ A t, x' i :=
          Finset.single_le_sum (f := x') (fun i _ => le_min (hx.1 i) zero_le_one) hj
    · simp only [not_exists, not_and, not_le] at h
      calc (1 : ℝ) ≤ ∑ i ∈ A t, x i := hx.2 t
        _ = ∑ i ∈ A t, x' i := Finset.sum_congr rfl fun i hi => (min_eq_left (h i hi).le).symm
  have hopt : IsOptimalFractionalCover E r x' := by
    refine ⟨hfrac, fun y hy => ?_⟩
    have hyc : (consTCover G d r).FractionalCover y :=
      ⟨fun j => (hy.1 j).1, fun t => hy.2 (A t) (Finset.mem_image_of_mem A (Finset.mem_univ t))⟩
    calc dotProduct r x' = ∑ e, r e * x' e := rfl
      _ ≤ ∑ e, r e * x e :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hr e)
      _ ≤ ∑ e, r e * y e := hmin y hyc
      _ = dotProduct r y := rfl
  -- Threshold rounding of `x'` at `1 / 3` keeps exactly the pairs with `3 x_e ≥ 1`.
  have hthr : thresholdSet x' 3 = univ.filter fun e => 1 ≤ 3 * x e := by
    ext e
    simp only [thresholdSet, Finset.mem_filter, Finset.mem_univ, true_and, hx', Nat.cast_ofNat]
    constructor
    · intro h
      have := h.trans (min_le_left _ _)
      linarith
    · intro h
      exact le_min (by linarith) (by norm_num)
  have hcov : (consTCover G d r).Covers (univ.filter fun e => 1 ≤ 3 * x e) := by
    rw [← hthr]
    refine (hcovE _).mpr (thresholdSet_isVertexCover (by norm_num) (fun e he => ?_) hfrac)
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
    exact (card_filter_mem_family_consTCover t).le
  have hle : ∀ F, (consTCover G d r).Covers F →
      (consTCover G d r).cost (univ.filter fun e => 1 ≤ 3 * x e) ≤
        3 * (consTCover G d r).cost F := by
    intro F hF
    have := thresholdSet_le_any_cover (k := 3) (by norm_num) hr hopt ((hcovE F).mp hF)
    rw [hthr] at this
    simpa [coverWeight, cost_consTCover] using this
  refine ⟨hcov, (covers_consTCover_iff _).mp hcov, hle, ?_⟩
  have hne : ({v | ∃ I : Finset (Sym2 V), (consTCover G d r).Covers I ∧
      v = (consTCover G d r).cost I} : Set ℝ).Nonempty :=
    Set.nonempty_of_mem (x := (consTCover G d r).cost (univ.filter fun e => 1 ≤ 3 * x e))
      ⟨_, hcov, rfl⟩
  have : (consTCover G d r).cost (univ.filter fun e => 1 ≤ 3 * x e) / 3 ≤
      (consTCover G d r).optimum := by
    refine le_csInf hne ?_
    rintro v ⟨F, hF, rfl⟩
    have := hle F hF
    linarith
  linarith

end SetCover

/-! ### The decision problem -/

section Decision

open MetaMathlibExt

/-- **Encoded Consistent-$k$-Paths instances.** An instance is a triple $(n, L, \theta)$ of a
natural number $n$ (the number of vertices, numbered $0, \dots, n - 1$), a list $L$ of quadruples
$(u, v, \delta, \rho)$, one for each edge $\{u, v\}$, with length $\delta$ and reward $\rho$, and
a natural number $\theta$ (the reward threshold).

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1, and section
"NP-Hardness of Consistent-k-Paths", proof of Theorem 1 (a solution of total reward at least a
threshold). -/
abbrev CPInstance := ℕ × List (ℕ × ℕ × ℕ × ℕ) × ℕ

namespace CPInstance

/-- **Graph of a list of edges.** For a list $L$ of quadruples $(u, v, \delta, \rho)$, the simple
graph on the natural numbers in which distinct $a$ and $b$ are adjacent when $\{a, b\} = \{u, v\}$
for some quadruple $(u, v, \delta, \rho)$ of $L$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1 (the graph of a subset
$S$ of edges). -/
def edgeGraph (L : List (ℕ × ℕ × ℕ × ℕ)) : SimpleGraph ℕ :=
  SimpleGraph.fromEdgeSet {e | ∃ x ∈ L, e = s(x.1, x.2.1)}

/-- **Edge lengths of a list of edges.** For a list $L$ of quadruples $(u, v, \delta, \rho)$ and
an unordered pair $e$ of natural numbers, the length $\delta$ of the first quadruple
$(u, v, \delta, \rho)$ of $L$ with $\{u, v\} = e$, and $0$ when there is none.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1 (the lengths $d(e)$). -/
def edgeLength (L : List (ℕ × ℕ × ℕ × ℕ)) (e : Sym2 ℕ) : ℝ :=
  ((L.find? fun x => s(x.1, x.2.1) = e).map fun x => (x.2.2.1 : ℝ)).getD 0

/-- **Well-formed instances.** An instance $(n, L, \theta)$ is well formed when every quadruple
$(u, v, \delta, \rho)$ of $L$ has $u < v < n$ and $\rho > 0$, and no two quadruples of $L$ have
the same pair $(u, v)$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1 (a graph whose edges have
a non-negative length and a positive reward). -/
def WellFormed (i : CPInstance) : Prop :=
  (∀ x ∈ i.2.1, x.1 < x.2.1 ∧ x.2.1 < i.1 ∧ 0 < x.2.2.2) ∧
    (i.2.1.map fun x => (x.1, x.2.1)).Nodup

/-- **Yes-instances of Consistent-$k$-Paths.** For a function $\kappa$ on the natural numbers,
an encoded instance $(n, L, \theta)$ is a yes-instance when some sublist $S$ of $L$ (a list
obtained from $L$ by deleting entries) has total reward
$\sum_{(u, v, \delta, \rho) \in S} \rho \ge \theta$ and the graph of $S$ is $\kappa(n)$-consistent
for the edge lengths of $L$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1 and Eq. (1), and section
"NP-Hardness of Consistent-k-Paths", proof of Theorem 1 (a solution with $R \ge 3|E| + \ell$). -/
def Feasible (κ : ℕ → ℕ) (i : CPInstance) : Prop :=
  ∃ S : List (ℕ × ℕ × ℕ × ℕ), S.Sublist i.2.1 ∧
    IsPathConsistent (edgeGraph S) (edgeLength i.2.1) (κ i.1) ∧
    i.2.2 ≤ (S.map fun x => x.2.2.2).sum

end CPInstance

open Classical in
/-- **The Consistent-$k$-Paths decision problem.** For a function $\kappa$ on the natural numbers,
the decision problem that accepts a bitstring exactly when it decodes, under the canonical
bitstring encoding, to an instance $(n, L, \theta)$ that is well formed (every quadruple
$(u, v, \delta, \rho)$ of $L$ has $u < v < n$ and $\rho > 0$, with no repeated pair $(u, v)$) and
is a yes-instance (some sublist of $L$ of total reward at least $\theta$ has a
$\kappa(n)$-consistent graph); bitstrings that decode to no instance are rejected.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1, Definitions 1 and 2, and
section "NP-Hardness of Consistent-k-Paths", Theorem 1. -/
noncomputable def consistentPathsDec (κ : ℕ → ℕ) : ComplexityTheory.DecisionProblem :=
  fun x =>
    match BitstringEncoding.bitDecode (α := CPInstance) x with
    | some i => decide (i.WellFormed ∧ i.Feasible κ)
    | none => false

/-- **Encoded instances with unit rewards.** An instance is a triple $(n, L, \theta)$ of a natural
number $n$, a list $L$ of triples $(u, v, \delta)$, one for each edge $\{u, v\}$, with length
$\delta$, and a natural number $\theta$; every edge has reward $1$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", Corollary 1
($r(e) = 1$ for all $e$). -/
abbrev CPUnitInstance := ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- **Instance of a unit-reward instance.** The encoded instance $(n, L', \theta)$ of a
unit-reward instance $(n, L, \theta)$, where $L'$ replaces each triple $(u, v, \delta)$ of $L$ by
the quadruple $(u, v, \delta, 1)$.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", Corollary 1. -/
def CPUnitInstance.toInstance (i : CPUnitInstance) : CPInstance :=
  (i.1, i.2.1.map fun x => (x.1, x.2.1, x.2.2, 1), i.2.2)

open Classical in
/-- **Consistent-$k$-Paths with unit rewards.** For a function $\kappa$ on the natural numbers,
the decision problem that accepts a bitstring exactly when it decodes, under the canonical
bitstring encoding, to a unit-reward instance $(n, L, \theta)$ whose instance (every reward set to
$1$) is well formed and is a yes-instance of Consistent-$\kappa$-Paths: every triple
$(u, v, \delta)$ of $L$ has $u < v < n$, no pair $(u, v)$ repeats, and some sublist of $L$ with at
least $\theta$ entries has a $\kappa(n)$-consistent graph. Bitstrings that decode to no
unit-reward instance are rejected.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", Corollary 1. -/
noncomputable def consistentPathsUnitDec (κ : ℕ → ℕ) : ComplexityTheory.DecisionProblem :=
  fun x =>
    match BitstringEncoding.bitDecode (α := CPUnitInstance) x with
    | some i => decide (i.toInstance.WellFormed ∧ i.toInstance.Feasible κ)
    | none => false

open Classical in
/-- **The decision problem on encoded instances.** For a function $\kappa$ on the natural numbers
and an instance $i$, the Consistent-$\kappa$-Paths decision problem accepts the canonical encoding
of $i$ exactly when $i$ is well formed and a yes-instance.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "Problem definition", Problem 1. -/
theorem consistentPathsDec_bitEncode (κ : ℕ → ℕ) (i : CPInstance) :
    consistentPathsDec κ (BitstringEncoding.bitEncode i) =
      decide (i.WellFormed ∧ i.Feasible κ) := by
  simp [consistentPathsDec, BitstringEncoding.bitDecode_bitEncode]

open Classical in
/-- **The unit-reward decision problem on encoded instances.** For a function $\kappa$ on the
natural numbers and a unit-reward instance $i$, the unit-reward Consistent-$\kappa$-Paths decision
problem accepts the canonical encoding of $i$ exactly when the instance of $i$ (every reward set
to $1$) is well formed and a yes-instance.

Source: G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford,
"Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for
Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", Corollary 1. -/
theorem consistentPathsUnitDec_bitEncode (κ : ℕ → ℕ) (i : CPUnitInstance) :
    consistentPathsUnitDec κ (BitstringEncoding.bitEncode i) =
      decide (i.toInstance.WellFormed ∧ i.toInstance.Feasible κ) := by
  simp [consistentPathsUnitDec, BitstringEncoding.bitDecode_bitEncode]

end Decision

end

end Domains.Biology.Omics.ChromosomeConformationMetricFiltering
