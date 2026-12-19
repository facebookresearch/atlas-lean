/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

/-!
# Ruzsa–Szemerédi graphs
-/

@[expose] public section

namespace SimpleGraph

/-- A simple graph $H$ is an **$(r,t)$-Ruzsa–Szemerédi graph** if $r$ and $t$ are positive
integers and its edges split into $t$ pairwise edge-disjoint matchings of $r$ edges each.
Each matching must be induced: the only edges of $H$ among its $2r$ endpoints are its own.
Different matchings may share vertices.

Source: [S. Assadi, S. Behnezhad, S. Khanna and H. Li, *On Regularity Lemma and Barriers
in Streaming and Dynamic Matching* (§3.3, opening paragraph and
Definition 3.6)][assadi2022regularity]. -/
def IsRuzsaSzemeredi {V : Type*} (H : SimpleGraph V) (r t : ℕ) : Prop :=
  0 < r ∧ 0 < t ∧ ∃ M : Fin t → H.Subgraph,
    (∀ i, (M i).IsMatching ∧ (M i).IsInduced ∧ (M i).edgeSet.encard = r) ∧
    (Pairwise fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
    (⋃ i, (M i).edgeSet) = H.edgeSet

end SimpleGraph
