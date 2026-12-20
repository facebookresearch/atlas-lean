/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
import CSLibExt.Foundations.Relation.Digraph

/-! # Exact walks after forgetting an adjacency-list presentation -/

example {V : Type*} (G : Cslib.Algorithms.Lean.DirectedAdjacency V) (a b : V) (n : ℕ) :
    G.toDigraph.ReachesIn n a b ↔ G.Walk n a b :=
  Digraph.reachesIn_iff_relatesInSteps

#print axioms Digraph.reachesIn_iff_relatesInSteps
