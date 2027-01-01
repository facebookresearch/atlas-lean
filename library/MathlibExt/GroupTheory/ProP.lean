/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Pro-$p$ groups

`IsProP` uses the indices of open normal subgroups to express the pro-$p$ condition.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeProPFixedSubgroupKourovka12Problem70Wanted

/-- **Pro-$p$ group.** For a natural number $p$, a group $G$ with a topology is a pro-$p$ group
when $G$ is compact, Hausdorff and totally disconnected, and every open normal subgroup of $G$ has
index $p^k$ for some $k \in \mathbb{N}$. -/
def IsProP (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ k : ℕ, N.index = p ^ k

end MathlibExt.GroupTheory.FreeProPFixedSubgroupKourovka12Problem70Wanted
