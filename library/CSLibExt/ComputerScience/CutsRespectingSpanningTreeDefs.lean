/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import CSLibExt.Algorithms.Lean.Random.KargerMinCut
public import Mathlib.Basic.NNReal.Defs

/-!
# Cuts that respect a spanning tree: definitions

Definitions of the edges crossing a Boolean vertex partition (`boundary`), the cuts that
`k`-respect a spanning tree (`KRespects`), the weight of a cut (`cutWeight`) and the minimum
2-respecting cut weight (`IsMinimumTwoRespectingCutWeight`), with the membership criterion for the
crossing edges (`mem_boundary`).
-/

namespace MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted

open Cslib.Algorithms.Lean.Karger
open scoped NNReal

@[expose] public section

/-- The undirected edges of `G` crossing the Boolean vertex partition `X`. -/
noncomputable def boundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : V → Bool) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ u v, e = s(u, v) ∧ X u ≠ X v

/-- A nontrivial cut `X` k-respects `T` when `k ≥ 1` and at most `k` tree edges cross it. -/
def KRespects {V : Type*} [Fintype V] (st : State V) {G : SimpleGraph V}
    (T : G.Subgraph) (k : ℤ) (X : V → Bool) : Prop :=
  IsCut st X ∧ 1 ≤ k ∧ ((boundary T.spanningCoe X).card : ℤ) ≤ k

/-- The weight of the cut in the original graph, counting each undirected edge once. -/
noncomputable def cutWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ≥0) (X : V → Bool) : ℝ≥0 :=
  ∑ e ∈ boundary G X, w e

/-- The minimum 2-respecting cut problem asks for the least original-graph cut weight
among the cuts that 2-respect `T`. This predicate also requires that the value is attained. -/
def IsMinimumTwoRespectingCutWeight {V : Type*} [Fintype V] (st : State V)
    (G : SimpleGraph V) (T : G.Subgraph) (w : Sym2 V → ℝ≥0) (m : ℝ≥0) : Prop :=
  IsLeast {a | ∃ X : V → Bool, KRespects st T 2 X ∧ cutWeight G w X = a} m

end

/-- **Edges crossing a Boolean vertex partition.** Let $G$ be a simple graph on a finite vertex
type $V$ and let $X$ be a function from $V$ to the Booleans, read as a partition of $V$ into the
vertices where $X$ is true and those where it is false. The boundary of $X$ in $G$ is the set of
edges of $G$ whose two endpoints get different values under $X$. For vertices $u$ and $v$, the
unordered pair $\{u, v\}$ lies in this boundary exactly when $u$ and $v$ are adjacent in $G$ and
$X(u) \ne X(v)$. In particular no pair $\{u, u\}$ lies in it, since $G$ has no loops.

Source: derived here. -/
public theorem mem_boundary {V : Type*} [Fintype V] (G : SimpleGraph V) (X : V → Bool)
    (u v : V) : s(u, v) ∈ boundary G X ↔ G.Adj u v ∧ X u ≠ X v := by
  unfold boundary
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.eq_iff]
  constructor
  · rintro ⟨h, x, y, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hxy⟩
    · exact ⟨h, hxy⟩
    · exact ⟨h, Ne.symm hxy⟩
  · rintro ⟨h, hne⟩
    exact ⟨h, u, v, Or.inl ⟨rfl, rfl⟩, hne⟩

end MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted
