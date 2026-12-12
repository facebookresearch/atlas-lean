/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary

/-- `G` is distance-hereditary: every connected induced subgraph preserves distances. -/
def IsDistanceHereditary {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, (G.induce S).Connected → ∀ u v : S, (G.induce S).dist u v = G.dist u v

end MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary
