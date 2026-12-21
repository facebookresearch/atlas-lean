/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Ramanujan graphs and bipartite Ramanujan graphs

The Ramanujan bound for degree `d` is `2 √(d - 1)`. The connected regular definition excludes
adjacency eigenvalues by value. The bipartite regular definition below instead omits only the
first and last ranks of the decreasing spectrum. This distinction matters for disconnected
graphs, where a trivial eigenvalue can have multiplicity greater than one.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite simple graph is Ramanujan of degree `d` if it is connected, `d`-regular, and every
adjacency eigenvalue other than `d` and `-d` has absolute value at most `2 √(d - 1)`.

See Marcus, Spielman, and Srivastava, [*Interlacing families I: bipartite Ramanujan graphs of
all degrees*](https://arxiv.org/abs/1304.4132v2), §2.1. -/
noncomputable def IsRamanujan (d : ℕ) : Prop :=
  G.Connected ∧ G.IsRegularOfDegree d ∧
    ∀ i : V,
      let ev := (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues i
      ev ≠ (d : ℝ) → ev ≠ -(d : ℝ) → |ev| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- A finite simple graph is bipartite Ramanujan of degree `d` if it is `d`-regular and
bipartite, and every adjacency eigenvalue except the first and last in decreasing order
has absolute value at most `2 √(d - 1)`. Eigenvalues are counted with multiplicity; only
those two ranks are omitted. The rank condition is vacuous on fewer than three vertices. -/
noncomputable def IsBipartiteRamanujan (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧ G.IsBipartite ∧
    ∀ i : Fin (Fintype.card V), 0 < i.val → i.val + 1 < Fintype.card V →
      |(G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀ i| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

end SimpleGraph
