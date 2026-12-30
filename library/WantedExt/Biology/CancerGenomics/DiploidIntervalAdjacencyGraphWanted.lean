/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.AlternatingEulerianTours

/-!
# Alternating walks in a diploid interval adjacency graph

We use the interval ends, edge labels and steps of `AlternatingEulerianTours`. Its
`IntervalAdjacencyGraph` excludes loops, so here the endpoints of a novel adjacency are
an unrestricted unordered pair. Counting occurrences in that pair counts a loop twice.
-/

namespace WantedExt.Biology.CancerGenomics.DiploidIntervalAdjacencyGraph

open Domains.Biology.CancerGenomics.AlternatingEulerianTours

variable {m : ℕ} {κ α : Type*} [Fintype κ] [Fintype α]

local notation "V" => IntervalEnd (Fin m × Bool)

/-- **Copy-number balance and alternating-walk decomposition.** Each of $m$ segments on each
of two haplotypes has a segment edge joining its tail to its head. These extremities are the
vertices. The two finite families of undirected adjacencies are reference edges, with at most
one reference incidence per vertex, and novel edges, which may be loops. Give each edge $e$
a natural multiplicity $\mu(e)$. At a vertex $v$ let $s(v)$ be the multiplicity of its segment
and $a(v)$ the sum of incident adjacency multiplicities, counting loops twice. Suppose
$s(v)=a(v)$ outside a set $T$ of telomeres and $s(v)>a(v)$ on $T$.

The $\mu(e)$ copies of all edges partition into nonempty walks alternating between segments
and adjacencies. Each open walk starts and ends in $T$ with segment edges; each closed walk
alternates also across the join. At each $t\in T$ there are exactly $s(t)-a(t)$ open ends,
counting both ends if a walk starts and finishes at $t$. If every component on the edges of
positive multiplicity and their endpoints meets $T$, the partition can use only open walks.
With no edge copies the partition is empty.

Source: [S. Aganezov and B. J. Raphael, *Reconstruction of clone- and haplotype-specific cancer
genome karyotypes from bulk tumor samples* (Methods: Diploid interval adjacency graph,
Theorem 1, and Supplemental Methods: On minimal path-cycle Eulerian decomposition of (D)IAGs)
(not read; unverified)][aganezov2020reconstruction]. -/
theorem_wanted exists_alternatingWalkDecomposition
    (ref : κ → Sym2 V) (novel : α → Sym2 V)
    (μ : Edge (Fin m × Bool) κ α → ℕ) (T : Set V)
    (hRef : ∀ v : V, (∑ r, (ref r).toMultiset.count v) ≤ 1) :
    let ends : Edge (Fin m × Bool) κ α → Sym2 V
      | .interval j => s(.s j, .t j)
      | .reference r => ref r
      | .variant a => novel a
    let segment (v : V) := μ (.interval v.interval)
    let degree (v : V) := ∑ e with e.isInterval = false, (ends e).toMultiset.count v * μ e
    let positive (u v : V) := ∃ e, 0 < μ e ∧ ends e = s(u, v)
    (∀ v ∉ T, segment v = degree v) → (∀ v ∈ T, degree v < segment v) →
      ∃ paths cycles : List (List (Step μ)),
        let walks := paths ++ cycles
        let copies := walks.flatten.map Step.copy
        copies.Nodup ∧ (∀ c, c ∈ copies) ∧
        (∀ ds ∈ walks, IntervalAdjacencyGraph.IsAlternating ds ∧
          ds.IsChain (fun d d' => d.tgt = d'.src) ∧ ∀ d ∈ ds, ends d.copy.1 = s(d.src, d.tgt)) ∧
        (∀ ds ∈ paths, ∃ a ∈ ds.head?, ∃ b ∈ ds.getLast?,
          a.src ∈ T ∧ b.tgt ∈ T ∧ a.copy.1.isInterval = true ∧ b.copy.1.isInterval = true) ∧
        (∀ ds ∈ cycles, ∃ a ∈ ds.head?, ∃ b ∈ ds.getLast?,
          a.src = b.tgt ∧ a.copy.1.isInterval ≠ b.copy.1.isInterval) ∧
        (∀ t ∈ T, (paths.filterMap fun ds => ds.head?.map Step.src).count t +
          (paths.filterMap fun ds => ds.getLast?.map Step.tgt).count t = segment t - degree t) ∧
        ((∀ u v, positive u v → ∃ t ∈ T, Relation.ReflTransGen positive u t) → cycles = [])

end WantedExt.Biology.CancerGenomics.DiploidIntervalAdjacencyGraph
