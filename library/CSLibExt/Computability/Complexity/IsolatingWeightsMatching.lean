/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Isolating weights for matchings of a given size in bipartite graphs

Weighted bipartite graphs with $n$ left and $n$ right vertices, encoded as
`Cslib.Complexity.Catalytic.Matching.WeightedBipartiteCode`, their matchings, minimum-weight
matchings of a given size, isolating weights (`WeightedBipartiteCode.Isolates`), and the
answers of the step that extends an isolating size by one edge
(`WeightedBipartiteCode.IsExtensionAnswer`), and the padded input of an instance
(`WeightedBipartiteCode.input`).

The perfect-matching case of isolation is `Cslib.Algorithms.Lean.Matrix.IsIsolatingEdmondsWeight`;
here matchings of every size are considered.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Catalytic.Matching

open scoped BigOperators

/-- **Encoded weighted bipartite graph.** A number $n$ of vertices on each side, and a list of
weighted edges $((u, v), w)$, each joining the left vertex $u$ to the right vertex $v$ with weight
$w \in \mathbb{N}$. The encoding is introduced here. -/
abbrev WeightedBipartiteCode := ℕ × List ((ℕ × ℕ) × ℕ)

namespace WeightedBipartiteCode

/-- **Valid encoded weighted bipartite graph.** For a polynomial $p$ with natural-number
coefficients, an encoded graph with $n$ vertices on each side is valid when every edge
$((u, v), w)$ has $u < n$, $v < n$ and $w \le p(n)$, and no edge $(u, v)$ is listed twice: an
$n \times n$ bipartite graph with a weight assignment $W : E \to \{0, \dots, p(n)\}$. The encoding
is introduced here. -/
def IsValid (p : Polynomial ℕ) (G : WeightedBipartiteCode) : Prop :=
  (∀ e ∈ G.2, e.1.1 < G.1 ∧ e.1.2 < G.1 ∧ e.2 ≤ p.eval G.1) ∧ (G.2.map Prod.fst).Nodup

/-- **Edges of an encoded graph.** For an encoded weighted bipartite graph, given by a number $n$
of vertices on each side and a list of weighted edges $((u, v), w)$ joining the left vertex $u$
to the right vertex $v$ with weight $w$, the edges are the set $E$ of the pairs $(u, v)$ listed
with some weight. The encoding is introduced here. -/
def edges (G : WeightedBipartiteCode) : Finset (ℕ × ℕ) :=
  (G.2.map Prod.fst).toFinset

/-- **Weight of an edge.** For an encoded weighted bipartite graph, given by a number $n$ of
vertices on each side and a list of weighted edges $((u, v), w)$ joining the left vertex $u$ to
the right vertex $v$ with weight $w$, the weight $W(e)$ of an edge $e$ is the weight listed with
$e$: the sum of the weights listed with $e$, which is that weight when $e$ is listed once, as in
a valid encoding. The encoding is introduced here. -/
def weight (G : WeightedBipartiteCode) (e : ℕ × ℕ) : ℕ :=
  ((G.2.filter fun a ↦ a.1 = e).map Prod.snd).sum

/-- **Matching.** A set $M$ of edges of a bipartite graph is a matching when no two different
edges of $M$ share their left vertex or their right vertex. Its size is the number of its edges.

Source: as defined on the repository page
`graph/roadmap/TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/`
`catalytic-randomness-and-time/isolating-weights-extend-matching-in-clp.md`,
which credits [A. Agarwala and I. Mertz, *Bipartite Matching is in Catalytic
Logspace*][agarwala2025matching] (not read; unverified). -/
def IsMatching (G : WeightedBipartiteCode) (M : Finset (ℕ × ℕ)) : Prop :=
  M ⊆ G.edges ∧ ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2

/-- **Weight of a set of edges.** The weight of a set $M$ of edges, in particular of a matching,
is the sum $\sum_{e \in M} W(e)$ of the weights of its edges.

Source: as defined on the repository page
`graph/roadmap/TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/`
`catalytic-randomness-and-time/isolating-weights-extend-matching-in-clp.md`,
which credits [A. Agarwala and I. Mertz, *Bipartite Matching is in Catalytic
Logspace*][agarwala2025matching] (not read; unverified). -/
def matchingWeight (G : WeightedBipartiteCode) (M : Finset (ℕ × ℕ)) : ℕ :=
  ∑ e ∈ M, G.weight e

/-- **Minimum-weight matching of size $k$.** A matching $M$ of size $k$ whose weight is at most
the weight of every matching of size $k$.

Source: as defined on the repository page
`graph/roadmap/TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/`
`catalytic-randomness-and-time/isolating-weights-extend-matching-in-clp.md`,
which credits [A. Agarwala and I. Mertz, *Bipartite Matching is in Catalytic
Logspace*][agarwala2025matching] (not read; unverified). -/
def IsMinWeightMatching (G : WeightedBipartiteCode) (k : ℕ) (M : Finset (ℕ × ℕ)) : Prop :=
  G.IsMatching M ∧ M.card = k ∧
    ∀ M', G.IsMatching M' → M'.card = k → G.matchingWeight M ≤ G.matchingWeight M'

/-- **Isolating weights.** The weights $W$ isolate size $k$ when the graph has a unique matching
$M^k$ of minimum weight among the matchings of size $k$; in particular it has a matching of
size $k$.

Source: as defined on the repository page
`graph/roadmap/TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/`
`catalytic-randomness-and-time/isolating-weights-extend-matching-in-clp.md`,
which credits [A. Agarwala and I. Mertz, *Bipartite Matching is in Catalytic
Logspace*][agarwala2025matching] (not read; unverified). -/
def Isolates (G : WeightedBipartiteCode) (k : ℕ) : Prop :=
  ∃! M, G.IsMinWeightMatching k M

/-- **Answer of the extension step.** For a size $k$, a tuple $(c, e, M_1, M_2)$ is a correct
answer for size $k + 1$ when it names one of three cases and, in the third, gives its witnesses:
$c = 0$ and the graph has no matching of size $k + 1$; $c = 1$ and the weights isolate size
$k + 1$; or $c = 2$, the edge lists $M_1$ and $M_2$ are minimum-weight matchings of size $k + 1$,
the edge $e$ does not lie in $M_1$ and lies in $M_2$, so that $e$ lies in some but not all of the
minimum-weight matchings of size $k + 1$. The three cases exclude each other. The encoding of the
answer is introduced here. -/
def IsExtensionAnswer (G : WeightedBipartiteCode) (k : ℕ)
    (a : ℕ × (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
  (a.1 = 0 ∧ ¬∃ M, G.IsMatching M ∧ M.card = k + 1) ∨
    (a.1 = 1 ∧ G.Isolates (k + 1)) ∨
    (a.1 = 2 ∧ G.IsMinWeightMatching (k + 1) a.2.2.1.toFinset ∧
      G.IsMinWeightMatching (k + 1) a.2.2.2.toFinset ∧ a.2.1 ∉ a.2.2.1 ∧ a.2.1 ∈ a.2.2.2)

/-- **Padded input of an instance.** For an encoded weighted bipartite graph $G$, given by a
number $n$ of vertices on each side and a list of weighted edges $((u, v), w)$, and a size $k$,
the input of $(G, k)$ is the bitstring of $n$ ones and a zero followed by the bitstring encoding
of $(G, k)$, so that the input is longer than $n$ for every graph, as an adjacency-matrix input
is. The padding is introduced here. -/
def input (G : WeightedBipartiteCode) (k : ℕ) : List Bool :=
  List.replicate G.1 true ++ false :: MetaMathlibExt.BitstringEncoding.bitEncode (G, k)

end WeightedBipartiteCode

end Cslib.Complexity.Catalytic.Matching
