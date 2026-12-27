/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Polar graphs and the edge-list model shared by restricted polarity problems -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete

namespace PolarityTriangleFree

/-- `G` is polar: its vertex set splits into a part `A` inducing a complete multipartite graph and
the rest `Aᶜ`, which induces a disjoint union of cliques (a cluster graph). -/
def IsPolar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ A : Set V, (G.induce A).IsCompleteMultipartite ∧ ClusterDeletion.IsClusterGraph (G.induce Aᶜ)

end PolarityTriangleFree

namespace PolarityTwoKTwoCFiveFree

open PolarityTriangleFree (IsPolar)

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev PolarityTwoKTwoCFiveFreeInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : PolarityTwoKTwoCFiveFreeInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- The graph is polar. -/
def PolarityTwoKTwoCFiveFreeFeasible (i : PolarityTwoKTwoCFiveFreeInstance) : Prop :=
  IsPolar (Graph i)

end PolarityTwoKTwoCFiveFree

end MetaMathlibExt.Complexity.NPComplete
