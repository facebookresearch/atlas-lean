/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Defs
public import Mathlib.Data.List.Basic

/-!
# Matchings and augmenting paths on edge lists

The list-level notions used to prove Edmonds' algorithm (`Blossom.Defs`) correct: adjacency in an
edge list (either orientation), matchings as lists of pairwise vertex-disjoint edges, maximum
matchings, and augmenting paths as vertex lists. Edges are read up to orientation throughout.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

/-- **Disjoint edges.** Two edges $e = (u_1, v_1)$ and $f = (u_2, v_2)$ are disjoint when they
share no endpoint: $u_1, v_1 \notin \{u_2, v_2\}$. -/
def Disj (e f : ℕ × ℕ) : Prop := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

/-- **Adjacency in an edge list.** Vertices $u \ne v$ are adjacent in $E$ when $(u, v) \in E$ or
$(v, u) \in E$. -/
def Adj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

/-- **Matching edge.** The pair $\{u, v\}$ is an edge of $M$ when $(u, v) \in M$ or
$(v, u) \in M$. -/
def InM (M : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ M ∨ (v, u) ∈ M

/-- **Covered vertex.** A vertex $x$ is covered by $M$ when it is an endpoint of an edge
of $M$. -/
def Covered (M : List (ℕ × ℕ)) (x : ℕ) : Prop := ∃ e ∈ M, e.1 = x ∨ e.2 = x

/-- **Matching of an edge list.** A list $M$ of pairs is a matching of $E$ when each pair
$(u, v) \in M$ is adjacent in $E$ and any two entries of $M$ at different positions are
disjoint. -/
structure IsMatching (E M : List (ℕ × ℕ)) : Prop where
  /-- Every entry is an edge of `E`. -/
  adj : ∀ e ∈ M, Adj E e.1 e.2
  /-- Entries at different positions share no vertex. -/
  pairwise : M.Pairwise Disj

/-- **Maximum matching of an edge list.** A matching $M$ of $E$ is maximum when every matching
of $E$ has at most $|M|$ entries. -/
def IsMaximum (E M : List (ℕ × ℕ)) : Prop :=
  IsMatching E M ∧ ∀ N, IsMatching E N → N.length ≤ M.length

/-- **Augmenting path.** A list $P = [p_0, \dots, p_t]$ of vertices is an $M$-augmenting path of
$E$ when it has no repetition, an even number $t + 1 \ge 2$ of entries, consecutive entries are
adjacent in $E$, the pair $\{p_i, p_{i+1}\}$ is an edge of $M$ exactly when $i$ is odd, and
$p_0$ and $p_t$ are not covered by $M$. -/
structure IsAugPath (E M : List (ℕ × ℕ)) (P : List ℕ) : Prop where
  /-- No vertex is repeated. -/
  nodup : P.Nodup
  /-- At least one edge. -/
  two_le : 2 ≤ P.length
  /-- An odd number of edges. -/
  even : P.length % 2 = 0
  /-- Consecutive vertices are adjacent. -/
  adj : ∀ i, i + 1 < P.length → Adj E (P.getD i 0) (P.getD (i + 1) 0)
  /-- Edges alternate, starting and ending outside the matching. -/
  alt : ∀ i, i + 1 < P.length → (InM M (P.getD i 0) (P.getD (i + 1) 0) ↔ i % 2 = 1)
  /-- The first vertex is not covered. -/
  head : ¬ Covered M (P.getD 0 0)
  /-- The last vertex is not covered. -/
  last : ¬ Covered M (P.getD (P.length - 1) 0)

end Cslib.Algorithms.Lean.Blossom
