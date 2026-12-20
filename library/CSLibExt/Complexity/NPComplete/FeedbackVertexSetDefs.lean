/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Instances and solutions of undirected FEEDBACK VERTEX SET
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- **Instances of FEEDBACK VERTEX SET.** An instance of FEEDBACK VERTEX SET is a triple
$(n, es, K)$ of a natural number $n$ (the number of vertices), a list $es$ of pairs of natural
numbers (the edges) and a natural number $K$ (the bound). -/
abbrev FeedbackVertexSetInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- **Graph of a FEEDBACK VERTEX SET instance.** For an instance $(n, es, K)$ of FEEDBACK VERTEX
SET, its graph is the simple graph on $\{0, \dots, n-1\}$ in which distinct vertices $i$ and
$j$ are adjacent when $(i, j)$ or $(j, i)$ belongs to $es$. -/
def Graph (i : FeedbackVertexSetInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- **Well-formed FEEDBACK VERTEX SET instances.** An instance $(n, es, K)$ of FEEDBACK VERTEX
SET is well formed when the list $es$ has no repeated entries and every pair $(u, v)$ in $es$
satisfies $u < n$, $v < n$ and $u \ne v$, and $(v, u)$ does not belong to $es$. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1

/-- **Feedback vertex sets within the bound.** An instance $(n, es, K)$ of FEEDBACK VERTEX SET is
feasible when there is a set $S$ of at most $K$ vertices of its graph such that the subgraph of
its graph induced on the vertices outside $S$ is acyclic. -/
def FeedbackVertexSetFeasible
    (i : FeedbackVertexSetInstance) : Prop :=
  ∃ S : Finset (Fin i.1), S.card ≤ i.2.2 ∧
    ((Graph i).induce (↑Sᶜ : Set (Fin i.1))).IsAcyclic

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
