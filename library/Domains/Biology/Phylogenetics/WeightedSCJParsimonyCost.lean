/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.WeightedSCJParsimony
public import Mathlib.Data.Set.Card

/-!
# Weighted SCJ instances in the memory of the unit-cost real RAM

Definitions in which
`WantedExt.Biology.Phylogenetics.WeightedSCJParsimonyWanted` states running times, on the
unit-cost real RAM `Cslib.Computability.RealExpRAM`, of the dynamic programs of N. Luhmann,
M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve, *The SCJ small parsimony
problem for weighted gene adjacencies (Extended version)*, arXiv:1603.08819v2 (2016), §3.3 and
§3.4, for the weighted SCJ labeling problem of
`Domains.Biology.Phylogenetics.WeightedSCJParsimony`.

## Main definitions

* `leafCount`, `NoUnary`, `conflictSize`: the number of leaves, the absence of nodes with a single
  child, and the largest number of extremities of a component of the global adjacency graph with
  at least three extremities.
* `taggedEntries`, `Clean`: the entries of finite data with their nodes, and finite data in which
  every entry names an adjacency and no node names one twice.
* `entryWord`, `input`, `Outputs`: the words of an entry, the memory layout of a real number and
  finite data, and the memories that hold the least weighted SCJ objective and an optimal
  labeling.

## References

* [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
  *The SCJ small parsimony problem for weighted gene adjacencies
  (Extended version)*][luhmann2016scj]
-/

public section

namespace Domains.Biology.Phylogenetics.WeightedSCJParsimony.Cost

variable {N : ℕ} {V : Type*}

open Classical in
/-- **Number of leaves of a weighted SCJ instance.** For an instance with finitely many nodes,
each node having an optional parent, the number of its leaves, the nodes that are no node's
parent.

Source: introduced here, for the number $n$ of leaves of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§3.4, p. 4)][luhmann2016scj]. -/
noncomputable def leafCount [Fintype V] (I : Instance N V) : ℕ :=
  (Finset.univ.filter fun v => I.IsLeaf v).card

open Classical in
/-- **Weighted SCJ instances without unary nodes.** An instance with finitely many nodes, each
node having an optional parent, has no unary nodes when every node that is not a leaf, that is
every node that is the parent of some node, is the parent of at least two nodes.

Source: introduced here, for the phylogenies of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§2.2, p. 2; §3.4, p. 4)][luhmann2016scj], whose bounds count the leaves of the tree. -/
def NoUnary [Fintype V] (I : Instance N V) : Prop :=
  ∀ v, ¬ I.IsLeaf v → 2 ≤ (Finset.univ.filter fun u => I.parent u = some v).card

/-- **Size of the largest conflicting component.** For an instance with $N$ markers, marker $i$
having the extremities $(i, \mathrm{false})$ and $(i, \mathrm{true})$, the largest number of
extremities of a connected component of its global adjacency graph that has at least three
extremities, and $0$ if there is none. In the global adjacency graph, two distinct extremities
$x$ and $y$ are adjacent when $\{x, y\}$ is a candidate adjacency of some node that is not a
leaf.

Source: introduced here, for the parameter $M$ of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§3.3 and §3.4, p. 4)][luhmann2016scj], the largest number of vertices of a conflicting
component there, a component without conflict having two vertices and one edge there. -/
noncomputable def conflictSize (I : Instance N V) : ℕ :=
  Finset.univ.sup fun x : Fin N × Bool =>
    if 3 ≤ (I.adjacencyGraph.connectedComponentMk x).supp.ncard then
      (I.adjacencyGraph.connectedComponentMk x).supp.ncard
    else 0

/-- **Entries of weighted SCJ finite data with their nodes.** For finite data $(N, L)$, node $k$
of $L$ being a pair $(q_k, E_k)$ of a parent index and a list $E_k$ of entries
$((x, y), (a, b))$ of two extremities and two natural numbers, the list of the pairs $(k, e)$ of
a node $k$ and an entry $e$ of $E_k$, node after node in increasing order and in the order of
$E_k$ within node $k$.

Source: introduced here. -/
def taggedEntries (r : RawInstance) :
    List (Fin r.2.length × (((ℕ × Bool) × (ℕ × Bool)) × ℕ × ℕ)) :=
  (List.finRange r.2.length).flatMap fun k => r.2[k].2.map fun e => (k, e)

/-- **Clean weighted SCJ finite data.** Finite data $(N, L)$, node $k$ of $L$ being a pair
$(q_k, E_k)$ of a parent index and a list $E_k$ of entries $((x, y), (a, b))$ of two
extremities and two natural numbers, are clean when, at every node $k$, the pair $(x, y)$ of
every entry of $E_k$ names an adjacency, that is $x = (i, s)$ and $y = (j, t)$ with $i < N$,
$j < N$ and $i \ne j$, and no two entries of $E_k$ name the same adjacency $\{x, y\}$.

Source: introduced here. -/
def Clean (r : RawInstance) : Prop :=
  ∀ k : Fin r.2.length, (r.2[k].2.map fun e => r.toAdjacency e.1).Nodup ∧
    ∀ e ∈ r.2[k].2, r.toAdjacency e.1 ≠ none

/-- **A word of an entry of weighted SCJ finite data.** For a pair $(k, ((i, s), (j, t)), (a, b))$
of a node $k$ and an entry $(((i, s), (j, t)), (a, b))$ of two extremities and two natural
numbers, and a natural number $m$, the $m$-th of the seven words $k$, $i$, $s$, $j$, $t$, $a$,
$b$ for $m < 7$, with $\mathrm{false}$ as $0$ and $\mathrm{true}$ as $1$, and the word $b$ for
$m \ge 7$.

Source: introduced here. -/
noncomputable def entryWord {n : ℕ} (g : Fin n × (((ℕ × Bool) × (ℕ × Bool)) × ℕ × ℕ)) (m : ℕ) :
    ℝ :=
  if m = 0 then ((g.1 : ℕ) : ℝ)
  else if m = 1 then (g.2.1.1.1 : ℝ)
  else if m = 2 then (if g.2.1.1.2 then 1 else 0)
  else if m = 3 then (g.2.1.2.1 : ℝ)
  else if m = 4 then (if g.2.1.2.2 then 1 else 0)
  else if m = 5 then (g.2.2.1 : ℝ)
  else (g.2.2.2 : ℝ)

/-- **Weighted SCJ finite data in the memory of the unit-cost real RAM.** For a real number
$\alpha$ and finite data $(N, L)$, node $k$ of $L$ being a pair $(q_k, E_k)$ of a parent index
and a list $E_k$ of entries $((x, y), (a, b))$, let $T$ be the list of the pairs $(k, e)$ of a
node $k$ and an entry $e$ of $E_k$, node after node and in list order. Word $0$ holds $\alpha$,
word $1$ holds $N$, word $2$ holds the number $|L|$ of nodes and word $3$ the length $|T|$;
word $4 + k$ holds $q_k$ for every node $k$; the seven words from $4 + |L| + 7g$ hold the
$g$-th pair $(k, ((i, s), (j, t)), (a, b))$ of $T$ as $k$, $i$, $s$, $j$, $t$, $a$, $b$, with
$\mathrm{false}$ as $0$ and $\mathrm{true}$ as $1$; every other word holds $0$.

Source: introduced here. -/
noncomputable def input (α : ℝ) (r : RawInstance) (w : ℕ) : ℝ :=
  if w = 0 then α
  else if w = 1 then r.1
  else if w = 2 then r.2.length
  else if w = 3 then (taggedEntries r).length
  else if w < 4 + r.2.length then (r.2.getD (w - 4) (0, [])).1
  else if h : (w - (4 + r.2.length)) / 7 < (taggedEntries r).length then
    entryWord (taggedEntries r)[(w - (4 + r.2.length)) / 7] ((w - (4 + r.2.length)) % 7)
  else 0

open Classical in
/-- **Output of a weighted SCJ solver.** For a real number $\alpha$ and finite data $(N, L)$, with
$T$ the list of the pairs $(k, e)$ of a node $k$ and an entry $e$ of $E_k$ as in `input`, a
memory is an output when there is an optimal labeling $\lambda$ of the instance of the data
for $\alpha$ such that word $0$ holds its weighted SCJ objective $D(\lambda)$ and, for every
$g < |T|$, word $1 + g$ holds $1$ if the pair of extremities of the $g$-th pair $(k, e)$ of $T$
names an adjacency of $\lambda(k)$, and $0$ otherwise. Here the instance of the data has the
nodes $0, \dots, |L| - 1$, node $k$ having the parent $q_k$ if $0 < k$ and $q_k < k$ and no parent
otherwise, the set $\mathrm{adj}(k)$ of the adjacencies named by the entries of $E_k$ (an entry
$((x, y), (a, b))$ names $\{x, y\}$ when $x = (i, s)$ and $y = (j, t)$ with $i < N$, $j < N$ and
$i \ne j$), and the weight $a / b$ ($0$ when $b = 0$) of the first entry of $E_k$ naming an
adjacency at $k$, and $0$ for the others; a labeling keeps $\mathrm{adj}(k)$ at every leaf $k$
and takes a consistent subset of $\mathrm{adj}(k)$, no extremity lying in two of its
adjacencies, at every other node; it is optimal when its objective

$$D(\lambda) = \sum_{k} \sum_{e \in A}
  \bigl(\alpha (1 - p_{k,e}) w_{k,e} + (1 - \alpha) c_{k,e}\bigr)$$

is the least among all labelings, where $A = \bigcup_k \mathrm{adj}(k)$, $w_{k,e}$ is the weight
of $e$ at $k$, $p_{k,e}$ is $1$ if $e \in \lambda(k)$ and $0$ otherwise, and $c_{k,e}$ is $1$ if
$k$ has a parent $u$ and exactly one of $\lambda(u)$ and $\lambda(k)$ contains $e$, and $0$
otherwise.

Source: introduced here, for the optimal labelings of
[N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Definition 2, p. 3; §3.3, p. 4)][luhmann2016scj], which its dynamic program finds. -/
def Outputs (α : ℝ) (r : RawInstance) (mem : ℕ → ℝ) : Prop :=
  ∃ lab, r.toInstance.IsOptimal α lab ∧ mem 0 = r.toInstance.objective α lab ∧
    ∀ (g : ℕ) (hg : g < (taggedEntries r).length),
      mem (1 + g) = if ∃ a ∈ r.toAdjacency (taggedEntries r)[g].2.1,
        a ∈ lab (taggedEntries r)[g].1 then 1 else 0

/-! ### Unfolding lemmas -/

open Classical in
-- Unfolds `leafCount`.
theorem leafCount_def [Fintype V] (I : Instance N V) :
    leafCount I = (Finset.univ.filter fun v => I.IsLeaf v).card := by
  rw [leafCount]

open Classical in
-- Unfolds `NoUnary`.
theorem noUnary_iff [Fintype V] (I : Instance N V) :
    NoUnary I ↔
      ∀ v, ¬ I.IsLeaf v → 2 ≤ (Finset.univ.filter fun u => I.parent u = some v).card := by
  rw [NoUnary]

-- Unfolds `conflictSize`.
theorem conflictSize_def (I : Instance N V) :
    conflictSize I = Finset.univ.sup fun x : Fin N × Bool =>
      if 3 ≤ (I.adjacencyGraph.connectedComponentMk x).supp.ncard then
        (I.adjacencyGraph.connectedComponentMk x).supp.ncard
      else 0 := by
  rw [conflictSize]

-- Unfolds `taggedEntries`.
theorem taggedEntries_def (r : RawInstance) :
    taggedEntries r =
      (List.finRange r.2.length).flatMap fun k => r.2[k].2.map fun e => (k, e) := by
  rw [taggedEntries]

-- Unfolds `Clean`.
theorem clean_iff (r : RawInstance) :
    Clean r ↔ ∀ k : Fin r.2.length, (r.2[k].2.map fun e => r.toAdjacency e.1).Nodup ∧
      ∀ e ∈ r.2[k].2, r.toAdjacency e.1 ≠ none := by
  rw [Clean]

-- Unfolds `input`.
theorem input_def (α : ℝ) (r : RawInstance) (w : ℕ) :
    input α r w =
      if w = 0 then α
      else if w = 1 then r.1
      else if w = 2 then r.2.length
      else if w = 3 then (taggedEntries r).length
      else if w < 4 + r.2.length then (r.2.getD (w - 4) (0, [])).1
      else if h : (w - (4 + r.2.length)) / 7 < (taggedEntries r).length then
        entryWord (taggedEntries r)[(w - (4 + r.2.length)) / 7] ((w - (4 + r.2.length)) % 7)
      else 0 := by
  rw [input]

-- Unfolds `entryWord`.
theorem entryWord_def {n : ℕ} (g : Fin n × (((ℕ × Bool) × (ℕ × Bool)) × ℕ × ℕ)) (m : ℕ) :
    entryWord g m =
      if m = 0 then ((g.1 : ℕ) : ℝ)
      else if m = 1 then (g.2.1.1.1 : ℝ)
      else if m = 2 then (if g.2.1.1.2 then 1 else 0)
      else if m = 3 then (g.2.1.2.1 : ℝ)
      else if m = 4 then (if g.2.1.2.2 then 1 else 0)
      else if m = 5 then (g.2.2.1 : ℝ)
      else (g.2.2.2 : ℝ) := by
  rw [entryWord]

open Classical in
-- Unfolds `Outputs`.
theorem outputs_iff (α : ℝ) (r : RawInstance) (mem : ℕ → ℝ) :
    Outputs α r mem ↔ ∃ lab, r.toInstance.IsOptimal α lab ∧
      mem 0 = r.toInstance.objective α lab ∧
      ∀ (g : ℕ) (hg : g < (taggedEntries r).length),
        mem (1 + g) = if ∃ a ∈ r.toAdjacency (taggedEntries r)[g].2.1,
          a ∈ lab (taggedEntries r)[g].1 then 1 else 0 := by
  rw [Outputs]

end Domains.Biology.Phylogenetics.WeightedSCJParsimony.Cost
