/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
public import Domains.Biology.Phylogenetics.PerfectPhylogenyMixture
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting solutions of the perfect phylogeny mixture problem

Qi, Pradhan and El-Kebir study a frequency matrix `F = (f_{p,c})` with `m` bulk samples `p` (rows)
and `n` mutations `c` (columns). A solution of the perfect phylogeny mixture (PPM) problem factors
`F = UB`, with `B` the complete perfect phylogeny matrix of a tree on the mutations, rooted at the
founder mutation, and `U` a mixture matrix whose rows sum to at most `1` (their Definitions 1–4
and Problem 1). By their Theorem 2, credited there to El-Kebir et al. (2015), the solutions are the
spanning arborescences of the ancestry graph `G_F` (their Definition 5) that satisfy the sum
condition. This file defines `G_F`, the branching coefficient (their Definition 6) and the
solutions, and proves their Facts 3, 4 and 6 on `G_F` and their upper bound on the number of
solutions (their Theorem 10). It also defines the number of solutions of an encoded two-sample
instance, the counting function of their Theorem 11.

## Main definitions

* `ancestryDigraph F`: the ancestry graph `G_F` on the mutations, with an edge `(c, d)` exactly
  when `c ≠ d` and `f_{p,c} ≥ f_{p,d}` in every sample `p`.
* `branchingCoefficient F`: the fraction of two-element sets of mutations joined by no edge of
  `G_F` in either direction.
* `ppmSolutions F`: the spanning arborescences of `G_F` satisfying the sum condition.
* `twoSampleSolutionCount`: the number of solutions of a two-sample instance with rational
  frequencies, encoded as a bitstring, and `0` on every other bitstring.

## Main results

* `ancestryDigraph_adj_of_reflTransGen`: in `G_F`, reachability between distinct mutations implies
  an edge (Fact 3 of the source).
* `not_adj_and_not_adj_iff`: two distinct mutations are joined by no edge exactly when each has
  the larger frequency in some sample (Fact 4).
* `not_reflTransGen_of_not_adj`: such mutations lie on distinct branches of every solution (the
  remark after Fact 3).
* `branchingCoefficient_eq_zero_of_le_one`: the branching coefficient vanishes when there is at
  most one sample (the paragraph after Definition 6).
* `isAcyclic_ancestryDigraph_iff`: `G_F` is acyclic exactly when `F` has no repeated columns
  (Fact 6).
* `roots_ancestryDigraph_eq_singleton`: without repeated columns, if `G_F` has a spanning
  arborescence, then all of them have the same root, the only source of `G_F`, whose frequencies
  dominate (Fact 6 and the paragraph after it, and Facts 3 and 7).
* `exists_mixtureMatrix_of_mem_ppmSolutions`: for a frequency matrix (entries in `[0, 1]`), a
  solution hung below the normal clone is a tree of the characterization
  `perfectPhylogenyMixture_iff_sumCondition`, and `F = UB` for a mixture matrix `U` and the clone
  matrix `B` of the hung tree.
* `card_ppmSolutions_le`: if `F` has no repeated columns and `r` is a mutation whose frequency in
  every sample is at least that of every mutation, then the number of solutions is at most the
  product of the in-degrees in `G_F` of the mutations other than `r` (Theorem 10).
* `ppmSolutions_subset_of_rows`: adding samples adds no edge of `G_F` and no solution, and does
  not lower the branching coefficient.

## Implementation notes

* Mutations are `Fin n`, numbered from `0`. The edge relation is that of `AncestryGraph`, whose
  vertices are the normal clone `0` (frequency `1`) and the mutations `1, …, n`, read on the
  mutation vertices and without loops. The source's Definition 5 does not exclude `c = d`; its
  Facts 6 and 7 and its in-degree count in the example after Theorem 10 are those of the loopless
  graph.
* `AncestryGraph` and the characterization `perfectPhylogenyMixture_iff_sumCondition` use the
  normal clone as root, which may have several children (several founder mutations). The
  solutions here have a single founder: for a frequency matrix (entries in `[0, 1]`),
  `exists_mixtureMatrix_of_mem_ppmSolutions` hangs a solution below the normal clone, as a tree
  of the characterization whose root has one child.
* The count is a number of spanning arborescences. For a frequency matrix, by the source's
  Definition 3, Proposition 1 and Theorem 2, each of them determines exactly one solution
  `(U, B)` of its Problem 2.

## References

* Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic deconvolution
  of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019), article 19,
  <https://doi.org/10.1186/s13015-019-0155-6>.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.PerfectPhylogenyMixtureCount

open WantedExt.Biology.PerfectPhylogenyMixtureWanted
open scoped Matrix

variable {m n : ℕ}

/-- **Ancestry graph on the mutations.** Let $F = (f_{p,c})$ be a real matrix whose $m$ rows are
samples $p$ and whose $n$ columns are mutations $c$. Its ancestry graph $G_F$ is the directed graph
on the $n$ mutations with an edge $(c, d)$ exactly when $c \ne d$ and $f_{p,c} \ge f_{p,d}$ for
every sample $p$.

Source: introduced here, for the ancestry graph of Y. Qi, D. Pradhan and M. El-Kebir, "Implications
of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors", Algorithms for
Molecular Biology 14 (2019), article 19, Definition 5, which is defined there for frequency
matrices, with entries in $[0, 1]$, without excluding $c = d$. -/
def ancestryDigraph (F : Matrix (Fin m) (Fin n) ℝ) : Digraph (Fin n) where
  Adj c d := c ≠ d ∧ AncestryGraph F c.succ d.succ

-- The edges of the ancestry graph on the mutations, unfolded.
@[simp] theorem ancestryDigraph_adj {F : Matrix (Fin m) (Fin n) ℝ} {c d : Fin n} :
    (ancestryDigraph F).Adj c d ↔ c ≠ d ∧ ∀ p, F p d ≤ F p c := by
  simp [ancestryDigraph, AncestryGraph, extFreq]

noncomputable instance instDecidableRelAdjAncestryDigraph (F : Matrix (Fin m) (Fin n) ℝ) :
    DecidableRel (ancestryDigraph F).Adj :=
  Classical.decRel _

-- Frequencies do not increase along a directed walk of the ancestry graph.
private theorem le_of_reflTransGen {F : Matrix (Fin m) (Fin n) ℝ} {c d : Fin n}
    (h : Relation.ReflTransGen (ancestryDigraph F).Adj c d) (p : Fin m) : F p d ≤ F p c := by
  induction h with
  | refl => exact le_rfl
  | tail _ hed ih => exact ((ancestryDigraph_adj.mp hed).2 p).trans ih

/-- **In the ancestry graph, reachability between distinct mutations implies an edge.** Let
$F = (f_{p,c})$ be a real matrix with $m$ rows (samples $p$) and $n$ columns (mutations $c$), and
let $G_F$ be its ancestry graph: the directed graph on the mutations with an edge $(c, d)$ exactly
when $c \ne d$ and $f_{p,c} \ge f_{p,d}$ for every sample $p$. If $c \ne d$ and $d$ is reachable
from $c$ along a directed walk in $G_F$, then $(c, d)$ is an edge of $G_F$.

Source: Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic
deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019),
article 19, Fact 3, which is stated there for frequency matrices, with entries in $[0, 1]$. -/
theorem ancestryDigraph_adj_of_reflTransGen {F : Matrix (Fin m) (Fin n) ℝ} {c d : Fin n}
    (h : Relation.ReflTransGen (ancestryDigraph F).Adj c d) (hcd : c ≠ d) :
    (ancestryDigraph F).Adj c d :=
  ancestryDigraph_adj.mpr ⟨hcd, le_of_reflTransGen h⟩

/-- **Incomparable mutations of the ancestry graph.** Let $F = (f_{p,c})$ be a real matrix with
$m$ rows (samples $p$) and $n$ columns (mutations $c$), and let $G_F$ be its ancestry graph: the
directed graph on the mutations with an edge $(c, d)$ exactly when $c \ne d$ and
$f_{p,c} \ge f_{p,d}$ for every sample $p$. For distinct mutations $c \ne d$, neither $(c, d)$ nor
$(d, c)$ is an edge of $G_F$ if and only if there are samples $p$ and $q$ with
$f_{p,c} > f_{p,d}$ and $f_{q,c} < f_{q,d}$.

Source: Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic
deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019),
article 19, Fact 4, which is stated there for frequency matrices, with entries in $[0, 1]$. -/
theorem not_adj_and_not_adj_iff {F : Matrix (Fin m) (Fin n) ℝ} {c d : Fin n} (hcd : c ≠ d) :
    ¬ (ancestryDigraph F).Adj c d ∧ ¬ (ancestryDigraph F).Adj d c ↔
      ∃ p q, F p d < F p c ∧ F q c < F q d := by
  simp only [ancestryDigraph_adj, ne_eq, hcd, Ne.symm hcd, not_false_eq_true, true_and,
    not_forall, not_le]
  exact ⟨fun ⟨⟨q, hq⟩, p, hp⟩ => ⟨p, q, hp, hq⟩, fun ⟨p, q, hp, hq⟩ => ⟨⟨q, hq⟩, p, hp⟩⟩

/-- **Incomparable mutations lie on distinct branches.** Let $F = (f_{p,c})$ be a real matrix
with $m$ rows (samples $p$) and $n$ columns (mutations $c$), and let $G_F$ be its ancestry graph:
the directed graph on the mutations with an edge $(c, d)$ exactly when $c \ne d$ and
$f_{p,c} \ge f_{p,d}$ for every sample $p$. Let $c \ne d$ be mutations such that neither $(c, d)$
nor $(d, c)$ is an edge of $G_F$, and let $T$ be a directed graph on the mutations all of whose
edges are edges of $G_F$. An example is a solution of the PPM problem: a spanning arborescence $T$
of $G_F$, that is, a rooted tree on the mutations whose edges are edges of $G_F$ and which reaches
every mutation from its root, that satisfies the sum condition
$f_{p,a} \ge \sum_{b \in \delta_T(a)} f_{p,b}$ for every sample $p$ and mutation $a$, where
$\delta_T(a)$ is the set of children of $a$ in $T$. Then neither of $c$ and $d$ is reachable from
the other along a directed walk in $T$. In a rooted tree $T$, neither is an ancestor of the other:
they lie on distinct branches.

Source: Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic
deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019),
article 19, the remark after Fact 3, which is stated there for the solutions of the PPM problem of a
frequency matrix, with entries in $[0, 1]$, and for pairs of mutations joined by no directed path of
$G_F$. -/
theorem not_reflTransGen_of_not_adj {F : Matrix (Fin m) (Fin n) ℝ} {T : Digraph (Fin n)}
    (hT : T ≤ ancestryDigraph F) {c d : Fin n} (hcd : c ≠ d)
    (h : ¬ (ancestryDigraph F).Adj c d ∧ ¬ (ancestryDigraph F).Adj d c) :
    ¬ Relation.ReflTransGen T.Adj c d ∧ ¬ Relation.ReflTransGen T.Adj d c := by
  have hmono : ∀ {a b : Fin n}, Relation.ReflTransGen T.Adj a b →
      Relation.ReflTransGen (ancestryDigraph F).Adj a b :=
    fun hab => Relation.ReflTransGen.mono (fun _ _ huv => hT huv) _ _ hab
  exact ⟨fun hcd' => h.1 (ancestryDigraph_adj_of_reflTransGen (hmono hcd') hcd),
    fun hdc => h.2 (ancestryDigraph_adj_of_reflTransGen (hmono hdc) hcd.symm)⟩

/-- **Branching coefficient of the ancestry graph.** Let $F = (f_{p,c})$ be a real matrix with $m$
rows (samples $p$) and $n$ columns (mutations $c$), and let $G_F$ be its ancestry graph: the
directed graph on the mutations with an edge $(c, d)$ exactly when $c \ne d$ and
$f_{p,c} \ge f_{p,d}$ for every sample $p$. Call two distinct mutations $c$ and $d$ incomparable
when $G_F$ has neither the edge $(c, d)$ nor the edge $(d, c)$. The branching coefficient
$\gamma(G_F)$ is the number of incomparable two-element sets $\{c, d\}$ of mutations divided by
$\binom{n}{2}$, the number of all two-element sets of mutations, with $0/0$ read as $0$ (the case
$n \le 1$).

Source: introduced here, for the branching coefficient of Y. Qi, D. Pradhan and M. El-Kebir,
"Implications of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors",
Algorithms for Molecular Biology 14 (2019), article 19, Definition 6, which is defined there for
frequency matrices, with entries in $[0, 1]$. -/
noncomputable def branchingCoefficient (F : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Finset.univ.filter fun cd : Fin n × Fin n => cd.1 < cd.2 ∧
      ¬ (ancestryDigraph F).Adj cd.1 cd.2 ∧ ¬ (ancestryDigraph F).Adj cd.2 cd.1).card /
    (n.choose 2 : ℝ)

/-- **The branching coefficient vanishes for a single sample.** Let $F = (f_{p,c})$ be a real
matrix with $m \le 1$ rows (samples $p$), such as a single sample, and $n$ columns (mutations $c$),
and let $G_F$ be its ancestry graph: the directed graph on the mutations with an edge $(c, d)$
exactly when $c \ne d$ and $f_{p,c} \ge f_{p,d}$ for every sample $p$. Then the branching
coefficient $\gamma(G_F)$ is $0$, where $\gamma(G_F)$ is the number of two-element sets
$\{c, d\}$ of mutations with neither $(c, d)$ nor $(d, c)$ an edge of $G_F$, divided by
$\binom{n}{2}$, with $0/0$ read as $0$.

Source: Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic
deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019),
article 19, the paragraph after Definition 6, which states it for a frequency matrix, with entries
in $[0, 1]$, and a single sample. -/
theorem branchingCoefficient_eq_zero_of_le_one (F : Matrix (Fin m) (Fin n) ℝ) (hm : m ≤ 1) :
    branchingCoefficient F = 0 := by
  have hsub : ∀ p q : Fin m, p = q := fun p q =>
    Fin.ext (by have := p.isLt; have := q.isLt; omega)
  have hempty : (Finset.univ.filter fun cd : Fin n × Fin n => cd.1 < cd.2 ∧
      ¬ (ancestryDigraph F).Adj cd.1 cd.2 ∧ ¬ (ancestryDigraph F).Adj cd.2 cd.1) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun cd _ hcd => ?_
    obtain ⟨p, q, hp, hq⟩ := (not_adj_and_not_adj_iff hcd.1.ne).mp hcd.2
    obtain rfl := hsub p q
    exact lt_asymm hp hq
  rw [branchingCoefficient, hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **The ancestry graph is acyclic exactly when no column repeats.** Let $F = (f_{p,c})$ be a
real matrix with $m$ rows (samples $p$) and $n$ columns (mutations $c$), and let $G_F$ be its
ancestry graph: the directed graph on the mutations with an edge $(c, d)$ exactly when $c \ne d$
and $f_{p,c} \ge f_{p,d}$ for every sample $p$. Then $G_F$ has no directed cycle (no mutation is
reachable from itself along a directed walk of positive length) if and only if $F$ has no
repeated columns, that is, any two distinct mutations $c \ne d$ have $f_{p,c} \ne f_{p,d}$ for
some sample $p$.

Source: Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic
deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019),
article 19, Fact 6, which is stated there for frequency matrices, with entries in $[0, 1]$. -/
theorem isAcyclic_ancestryDigraph_iff (F : Matrix (Fin m) (Fin n) ℝ) :
    (ancestryDigraph F).IsAcyclic ↔ Function.Injective Fᵀ := by
  constructor
  · intro h c d hcd
    by_contra hne
    have hcol : ∀ p, F p c = F p d := fun p => congrFun hcd p
    have h1 : (ancestryDigraph F).Adj c d :=
      ancestryDigraph_adj.mpr ⟨hne, fun p => (hcol p).ge⟩
    have h2 : (ancestryDigraph F).Adj d c :=
      ancestryDigraph_adj.mpr ⟨Ne.symm hne, fun p => (hcol p).le⟩
    exact h c (Relation.TransGen.head h1 (Relation.TransGen.single h2))
  · intro hF v hv
    obtain ⟨w, hvw, hwv⟩ := Relation.TransGen.head'_iff.mp hv
    obtain ⟨hne, hle⟩ := ancestryDigraph_adj.mp hvw
    exact hne (hF (funext fun p => le_antisymm (le_of_reflTransGen hwv p) (hle p)))

-- The root of a spanning arborescence of the ancestry graph has the largest frequencies.
private theorem le_of_isRootedTree {F : Matrix (Fin m) (Fin n) ℝ} {T : Digraph (Fin n)}
    (hT : T ≤ ancestryDigraph F) {r : Fin n} (hr : T.IsRootedTree r) (p : Fin m) (c : Fin n) :
    F p c ≤ F p r :=
  le_of_reflTransGen (Relation.ReflTransGen.mono (fun _ _ huv => hT huv) _ _ (hr.2.2.2 c)) p

/-- **Spanning arborescences of the ancestry graph share their root.** Let $F = (f_{p,c})$ be a
real matrix with $m$ rows (samples $p$) and $n$ columns (mutations $c$) and no repeated columns
(any two distinct mutations differ in some sample), and let $G_F$ be its ancestry graph: the
directed graph on the mutations with an edge $(c, d)$ exactly when $c \ne d$ and
$f_{p,c} \ge f_{p,d}$ for every sample $p$. Let $T$ be a spanning arborescence of $G_F$ with root
$r$: a directed graph on the mutations all of whose edges are edges of $G_F$, with no edge into
$r$, exactly one edge into every other mutation, and every mutation reachable from $r$ along a
directed walk. Then $r$ is the only mutation with no incoming edge in $G_F$, every spanning
arborescence of $G_F$ has root $r$, and $f_{p,r} \ge f_{p,c}$ for every sample $p$ and mutation
$c$.

Source: Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic
deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019),
article 19, Fact 6 and the paragraph after it, and, for the dominance of the root, Facts 3 and 7,
which are stated there for frequency matrices, with entries in $[0, 1]$. -/
theorem roots_ancestryDigraph_eq_singleton {F : Matrix (Fin m) (Fin n) ℝ}
    (hF : Function.Injective Fᵀ) {T : Digraph (Fin n)} (hT : T ≤ ancestryDigraph F) {r : Fin n}
    (hr : T.IsRootedTree r) :
    (ancestryDigraph F).roots = {r} ∧
      (∀ (T' : Digraph (Fin n)) (r' : Fin n), T' ≤ ancestryDigraph F → T'.IsRootedTree r' →
        r' = r) ∧
      ∀ p c, F p c ≤ F p r := by
  have hmax := le_of_isRootedTree hT hr
  refine ⟨?_, fun T' r' hT' hr' => ?_, hmax⟩
  · ext c
    rw [Digraph.mem_roots, Finset.mem_singleton]
    constructor
    · intro hc
      by_contra hcr
      exact hc r (ancestryDigraph_adj.mpr ⟨Ne.symm hcr, fun p => hmax p c⟩)
    · rintro rfl u hu
      obtain ⟨hne, hle⟩ := ancestryDigraph_adj.mp hu
      exact hne (hF (funext fun p => le_antisymm (hmax p u) (hle p)))
  · have hmax' := le_of_isRootedTree hT' hr'
    exact hF (funext fun p => le_antisymm (hmax p r') (hmax' p r))

open Classical in
/-- **Solutions of the perfect phylogeny mixture problem.** Let $F = (f_{p,c})$ be a real matrix
with $m$ rows (samples $p$) and $n$ columns (mutations $c$), and let $G_F$ be its ancestry graph:
the directed graph on the mutations with an edge $(c, d)$ exactly when $c \ne d$ and
$f_{p,c} \ge f_{p,d}$ for every sample $p$. The solutions of the perfect phylogeny mixture (PPM)
problem for $F$ are the spanning arborescences $T$ of $G_F$ satisfying the sum condition. Here $T$
is a directed graph on the mutations all of whose edges are edges of $G_F$ and which is a rooted
tree at some mutation $r$: no edge enters $r$, exactly one edge enters every other mutation, and
every mutation is reachable from $r$ along a directed walk. The sum condition requires
$f_{p,c} \ge \sum_{d \in \delta_T(c)} f_{p,d}$ for every sample $p$ and mutation $c$, where
$\delta_T(c)$ is the set of children of $c$ in $T$, the mutations $d$ with an edge $(c, d)$ in $T$.
With no mutations ($n = 0$) there is no solution.

Source: introduced here, for the solutions of the PPM problem of Y. Qi, D. Pradhan and M. El-Kebir,
"Implications of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors",
Algorithms for Molecular Biology 14 (2019), article 19, Problems 1 and 2, Theorem 2 and the sum
condition (SC), which are defined there for frequency matrices, with entries in $[0, 1]$, as the
pairs of a complete perfect phylogeny matrix and a mixture matrix whose product is the frequency
matrix, and which its Theorem 2, credited there to El-Kebir et al., identifies with these spanning
arborescences. -/
noncomputable def ppmSolutions (F : Matrix (Fin m) (Fin n) ℝ) : Finset (Digraph (Fin n)) :=
  Finset.univ.filter fun T => T ≤ ancestryDigraph F ∧ (∃ r, T.IsRootedTree r) ∧
    ∀ p c, ∑ d ∈ Finset.univ.filter (T.Adj c ·), F p d ≤ F p c

open Classical in
-- Membership in the set of solutions, unfolded.
theorem mem_ppmSolutions {F : Matrix (Fin m) (Fin n) ℝ} {T : Digraph (Fin n)} :
    T ∈ ppmSolutions F ↔ T ≤ ancestryDigraph F ∧ (∃ r, T.IsRootedTree r) ∧
      ∀ p c, ∑ d ∈ Finset.univ.filter (T.Adj c ·), F p d ≤ F p c := by
  simp [ppmSolutions]

/-- **Every PPM solution gives a factorization.** Let $F = (f_{p,c})$ be a frequency matrix with
$m$ rows (samples $p$) and $n$ columns (mutations $c$), with entries in $[0, 1]$. Let $T$ be a
solution of the perfect phylogeny mixture (PPM) problem for $F$ with root $r$: a rooted tree at $r$
on the mutations, reaching every mutation from $r$, all of whose edges $(c, d)$ have $c \ne d$ and
$f_{p,c} \ge f_{p,d}$ for every sample $p$, and satisfying the sum condition
$f_{p,c} \ge \sum_{d \in \delta_T(c)} f_{p,d}$ for every sample $p$ and mutation $c$, where
$\delta_T(c)$ is the set of children of $c$ in $T$. Hang $T$ below the normal clone: let $S$ be the
directed graph on $\{0, 1, \dots, n\}$, with $0$ the normal clone and $c + 1$ the vertex of the
mutation $c$, that has an edge from $0$ to $r + 1$ and an edge from $c + 1$ to $d + 1$ for every
edge $(c, d)$ of $T$, and no other edge. Write $\bar f_{p,0} = 1$ and $\bar f_{p,c+1} = f_{p,c}$.
Then $S$ is a rooted tree at $0$ (no edge enters $0$, exactly one edge enters every other vertex,
and every vertex is reachable from $0$); every edge $(j, j')$ of $S$ has $j = 0$ or
$\bar f_{p,j} \ge \bar f_{p,j'}$ for every sample $p$; $S$ satisfies the sum condition
$\bar f_{p,j} \ge \sum_{j' \in \delta_S(j)} \bar f_{p,j'}$ for every sample $p$ and vertex $j$,
where $\delta_S(j)$ is the set of children of $j$ in $S$; and
$F = UB$ for some mixture matrix $U$, an $m \times (n + 1)$ matrix with entries in $[0, 1]$ and
rows summing to $1$, where $B$ is the clone matrix of $S$, the $(n + 1) \times n$ matrix with
entry $1$ in row $\ell$ and column $c$ when $c + 1$ lies on the path from $0$ to $\ell$ in $S$, and
$0$ otherwise.

Source: Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic
deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019),
article 19, Theorem 2, credited there to El-Kebir et al., which states the correspondence between
factorizations and these spanning arborescences with the normal clone omitted, for mixture matrices
whose rows sum to at most $1$. -/
theorem exists_mixtureMatrix_of_mem_ppmSolutions (F : Matrix (Fin m) (Fin n) ℝ)
    (hF : ∀ p c, 0 ≤ F p c ∧ F p c ≤ 1) {T : Digraph (Fin n)} (hT : T ∈ ppmSolutions F)
    {r : Fin n} (hr : T.IsRootedTree r) (S : Fin (n + 1) → Fin (n + 1) → Prop)
    (hS : ∀ a b, S a b ↔ (a = 0 ∧ b = r.succ) ∨ ∃ c d, a = c.succ ∧ b = d.succ ∧ T.Adj c d) :
    ({ Adj := S } : Digraph (Fin (n + 1))).IsRootedTree 0 ∧
      (∀ j j', S j j' → AncestryGraph F j j') ∧ SumCondition F S ∧
      ∃ U, IsMixtureMatrix U ∧ F = U * cloneMatrix S := by
  classical
  obtain ⟨hle, -, hsum⟩ := mem_ppmSolutions.mp hT
  -- The edges of `S` out of the normal clone, into it, and between mutations.
  have hS0 : ∀ b, S 0 b ↔ b = r.succ := by
    intro b
    rw [hS]
    constructor
    · rintro (⟨-, h⟩ | ⟨c, d, hc, -, -⟩)
      · exact h
      · exact absurd hc.symm (Fin.succ_ne_zero c)
    · exact fun h => Or.inl ⟨rfl, h⟩
  have hSto0 : ∀ a, ¬ S a 0 := by
    intro a h
    rcases (hS a 0).mp h with ⟨-, h⟩ | ⟨c, d, -, hd, -⟩
    · exact Fin.succ_ne_zero r h.symm
    · exact Fin.succ_ne_zero d hd.symm
  have hSs : ∀ c d, S c.succ d.succ ↔ T.Adj c d := by
    intro c d
    rw [hS]
    constructor
    · rintro (⟨h, -⟩ | ⟨c', d', hc, hd, h⟩)
      · exact absurd h (Fin.succ_ne_zero c)
      · rwa [Fin.succ_inj.mp hc, Fin.succ_inj.mp hd]
    · exact fun h => Or.inr ⟨c, d, rfl, rfl, h⟩
  have htree : ({ Adj := S } : Digraph (Fin (n + 1))).IsRootedTree 0 := by
    refine Digraph.isRootedTree_iff.mpr ⟨hSto0, fun v hv => ?_, fun v => ?_⟩
    · obtain ⟨d, rfl⟩ := Fin.exists_succ_eq.mpr hv
      by_cases hd : d = r
      · subst hd
        refine ⟨0, (hS0 _).mpr rfl, fun u hu => ?_⟩
        cases u using Fin.cases with
        | zero => rfl
        | succ c => exact absurd ((hSs c d).mp hu) (hr.2.1 c)
      · obtain ⟨p, hp, huniq⟩ := hr.2.2.1 d hd
        refine ⟨p.succ, (hSs p d).mpr hp, fun u hu => ?_⟩
        cases u using Fin.cases with
        | zero => exact absurd (Fin.succ_inj.mp ((hS0 _).mp hu)) hd
        | succ c => rw [huniq c ((hSs c d).mp hu)]
    · cases v using Fin.cases with
      | zero => exact .refl
      | succ d =>
        exact Relation.ReflTransGen.head ((hS0 _).mpr rfl)
          (Relation.ReflTransGen.lift Fin.succ (fun a b h => (hSs a b).mpr h) _ _ (hr.2.2.2 d))
  have hanc : ∀ j j', S j j' → AncestryGraph F j j' := by
    intro j j' h
    rcases (hS j j').mp h with ⟨rfl, -⟩ | ⟨c, d, rfl, rfl, hcd⟩
    · exact Or.inl rfl
    · exact (hle hcd).2
  have hsumS : SumCondition F S := by
    intro i j
    cases j using Fin.cases with
    | zero =>
      have hch : children S 0 = {r.succ} := by
        ext j'
        simp [children, hS0]
      rw [hch, Finset.sum_singleton]
      simpa [extFreq] using (hF i r).2
    | succ c =>
      have hch : children S c.succ = (Finset.univ.filter (T.Adj c ·)).map (Fin.succEmb n) := by
        ext j'
        cases j' using Fin.cases with
        | zero => simp [children, hSto0]
        | succ d => simp [children, hSs]
      rw [hch, Finset.sum_map]
      simpa [extFreq] using hsum i c
  exact ⟨htree, hanc, hsumS,
    (perfectPhylogenyMixture_iff_sumCondition F hF).2 S htree hanc hsumS⟩

/-- **Upper bound on the number of PPM solutions.** Let $F = (f_{p,c})$ be a real matrix with $m$
rows (samples $p$) and $n$ columns (mutations $c$) and no repeated columns (any two distinct
mutations differ in some sample), and let $r$ be a mutation with $f_{p,r} \ge f_{p,c}$ for every
sample $p$ and mutation $c$. Let $G_F$ be the ancestry graph of $F$: the directed graph on the
mutations with an edge $(c, d)$ exactly when $c \ne d$ and $f_{p,c} \ge f_{p,d}$ for every sample
$p$. Call a solution of the perfect phylogeny mixture (PPM) problem for $F$ a spanning
arborescence $T$ of $G_F$ (all edges of $T$ are edges of $G_F$, and $T$ is a rooted tree reaching
every mutation from its root) satisfying the sum condition
$f_{p,c} \ge \sum_{d \in \delta_T(c)} f_{p,d}$ for every sample $p$ and mutation $c$, where
$\delta_T(c)$ is the set of children of $c$ in $T$. Then the number of solutions is at most
$\prod_{c \ne r} \deg^{\mathrm{in}}_{G_F}(c)$, the product over the mutations $c \ne r$ of the
number $\deg^{\mathrm{in}}_{G_F}(c)$ of edges of $G_F$ entering $c$.

Source: Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic
deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019),
article 19, Theorem 10, which is stated there for frequency matrices, with entries in $[0, 1]$. -/
theorem card_ppmSolutions_le (F : Matrix (Fin m) (Fin n) ℝ) (hF : Function.Injective Fᵀ)
    (r : Fin n) (hr : ∀ p c, F p c ≤ F p r) :
    (ppmSolutions F).card ≤
      ∏ c ∈ Finset.univ.erase r, ((ancestryDigraph F).parentsOf c).card := by
  classical
  -- A solution is sent to the family of its parent sets, which determines it: the root `r` has
  -- no parent and every other mutation has exactly one, an in-neighbour in `G_F`. The source
  -- instead counts all spanning arborescences with Tutte's directed matrix-tree theorem, whose
  -- reduced Laplacian is triangular in a topological order (its Lemma 9).
  -- Every solution is a rooted tree at `r`.
  have hroot : ∀ T ∈ ppmSolutions F, T.IsRootedTree r := by
    intro T hT
    obtain ⟨hle, ⟨r', hr'⟩, -⟩ := mem_ppmSolutions.mp hT
    have hmax := le_of_isRootedTree hle hr'
    have hrr : r' = r := hF (funext fun p => le_antisymm (hr p r') (hmax p r))
    exact hrr ▸ hr'
  -- A digraph is determined by the parents of its vertices. In a solution, `r` has none and
  -- every other mutation has exactly one, one of its parents in `G_F`.
  let S : Fin n → Finset (Finset (Fin n)) := fun c =>
    if c = r then {∅} else ((ancestryDigraph F).parentsOf c).image singleton
  calc (ppmSolutions F).card ≤ (Fintype.piFinset S).card := by
        refine Finset.card_le_card_of_injOn (fun T c => T.parentsOf c) (fun T hT => ?_)
          (fun T₁ _ T₂ _ h => ?_)
        · have hT' := Finset.mem_coe.mp hT
          have hTr := hroot T hT'
          rw [Finset.mem_coe, Fintype.mem_piFinset]
          intro c
          by_cases hc : c = r
          · subst hc
            simpa [S, Finset.eq_empty_iff_forall_notMem, Digraph.mem_parentsOf] using hTr.2.1
          · obtain ⟨u, hu, huniq⟩ := hTr.2.2.1 c hc
            simp only [S, hc, ite_false, Finset.mem_image]
            refine ⟨u, Digraph.mem_parentsOf.mpr ((mem_ppmSolutions.mp hT').1 hu), ?_⟩
            ext w
            simp only [Finset.mem_singleton, Digraph.mem_parentsOf]
            exact ⟨fun hw => hw ▸ hu, huniq w⟩
        · refine Digraph.ext (funext fun u => funext fun v => propext ?_)
          rw [← Digraph.mem_parentsOf (G := T₁), ← Digraph.mem_parentsOf (G := T₂)]
          exact Iff.of_eq (congrArg (u ∈ ·) (congrFun h v))
    _ = ∏ c ∈ Finset.univ.erase r, ((ancestryDigraph F).parentsOf c).card := by
        rw [Fintype.card_piFinset,
          ← Finset.mul_prod_erase Finset.univ (fun c => (S c).card) (Finset.mem_univ r)]
        simp only [S, ite_true, Finset.card_singleton, one_mul]
        refine Finset.prod_congr rfl fun c hc => ?_
        simp only [Finset.ne_of_mem_erase hc, ite_false]
        exact Finset.card_image_of_injective _ Finset.singleton_injective

/-- **Adding samples adds no edge and no solution.** Let $F = (f_{p,c})$ and $F' = (f'_{p,c})$ be
real matrices with the same $n$ columns (mutations $c$) and with $m$ and $m'$ rows (samples $p$),
such that every row of $F$ is also a row of $F'$, as when $F'$ records the samples of $F$ and more.
For such a matrix $M = (\mu_{p,c})$, let $G_M$ be its ancestry graph, the directed graph on the
mutations with an edge $(c, d)$ exactly when $c \ne d$ and $\mu_{p,c} \ge \mu_{p,d}$ for every
sample $p$; let $\gamma(G_M)$ be its branching coefficient, the number of two-element sets
$\{c, d\}$ of mutations with neither $(c, d)$ nor $(d, c)$ an edge of $G_M$, divided by
$\binom{n}{2}$, with $0/0$ read as $0$; and call a solution of the perfect phylogeny mixture (PPM)
problem for $M$ a spanning arborescence $T$ of $G_M$ (all edges of $T$ are edges of $G_M$, and $T$
is a rooted tree reaching every mutation from its root) satisfying the sum condition
$\mu_{p,c} \ge \sum_{d \in \delta_T(c)} \mu_{p,d}$ for every sample $p$ and mutation $c$, where
$\delta_T(c)$ is the set of children of $c$ in $T$. Then every edge of $G_{F'}$ is an edge of $G_F$,
$\gamma(G_F) \le \gamma(G_{F'})$, every solution for $F'$ is a solution for $F$, and $F'$ has at
most as many solutions as $F$.

Source: derived here. -/
theorem ppmSolutions_subset_of_rows {m' : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    (F' : Matrix (Fin m') (Fin n) ℝ) (h : ∀ p, ∃ p', F' p' = F p) :
    ancestryDigraph F' ≤ ancestryDigraph F ∧
      branchingCoefficient F ≤ branchingCoefficient F' ∧
      ppmSolutions F' ⊆ ppmSolutions F ∧ (ppmSolutions F').card ≤ (ppmSolutions F).card := by
  have hle : ancestryDigraph F' ≤ ancestryDigraph F := by
    intro c d hcd
    obtain ⟨hne, hcd⟩ := ancestryDigraph_adj.mp hcd
    refine ancestryDigraph_adj.mpr ⟨hne, fun p => ?_⟩
    obtain ⟨p', hp'⟩ := h p
    simpa [hp'] using hcd p'
  have hsub : ppmSolutions F' ⊆ ppmSolutions F := by
    intro T hT
    obtain ⟨hT, hroot, hsum⟩ := mem_ppmSolutions.mp hT
    refine mem_ppmSolutions.mpr ⟨fun u v huv => hle (hT huv), hroot, fun p c => ?_⟩
    obtain ⟨p', hp'⟩ := h p
    simpa [hp'] using hsum p' c
  refine ⟨hle, ?_, hsub, Finset.card_le_card hsub⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun cd hcd => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcd ⊢
  exact ⟨hcd.1, fun h' => hcd.2.1 (hle h'), fun h' => hcd.2.2 (hle h')⟩

open Classical Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution in
/-- **Number of PPM solutions of an encoded two-sample instance.** For a bitstring $x$, let
$N(x)$ be defined as follows. If $x$ decodes, under the canonical bitstring encoding, to a pair of
lists $((a_{0,c}, b_{0,c}))_{c < n}$ and $((a_{1,c}, b_{1,c}))_{c < n}$ of pairs of natural numbers,
of the same length $n$, with $0 < b_{p,c}$ and $a_{p,c} \le b_{p,c}$ for every pair, then $N(x)$ is
the number of solutions of the perfect phylogeny mixture (PPM) problem for the $2 \times n$
frequency matrix $F$ with entries $f_{p,c} = a_{p,c} / b_{p,c}$ (sample $p \in \{0, 1\}$, mutation
$c$). Otherwise $N(x) = 0$. A solution is a spanning arborescence $T$ of the ancestry graph $G_F$
satisfying the sum condition: $G_F$ is the directed graph on the mutations with an edge $(c, d)$
exactly when $c \ne d$ and $f_{p,c} \ge f_{p,d}$ for both samples $p$; all edges of $T$ are edges
of $G_F$, and $T$ is a rooted tree reaching every mutation from its root; and
$f_{p,c} \ge \sum_{d \in \delta_T(c)} f_{p,d}$ for both samples $p$ and every mutation $c$, where
$\delta_T(c)$ is the set of children of $c$ in $T$.

Source: introduced here, for the counting problem #PPM of Y. Qi, D. Pradhan and M. El-Kebir,
"Implications of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors",
Algorithms for Molecular Biology 14 (2019), article 19, Problem 2 and Theorem 11, restricted to two
samples as in Theorem 11 there; the source counts the pairs of a complete perfect phylogeny matrix
and a mixture matrix whose product is the frequency matrix, which its Theorem 2 identifies with
these spanning arborescences. -/
noncomputable def twoSampleSolutionCount (x : List Bool) : ℕ :=
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | some i =>
    if WellFormed i then
      (ppmSolutions (Matrix.of fun (p : Fin 2) (c : Fin i.numChars) => stateOneFreq i p c)).card
    else 0
  | none => 0

end Domains.Biology.Phylogenetics.PerfectPhylogenyMixtureCount
