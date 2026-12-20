/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Q-subgroups and the congruence extension property -/

@[expose] public section

namespace Subgroup

/-- A subgroup `K` of a group `G` is a Q-subgroup (has the congruence extension property)
if, for every normal subgroup `N` of `K`, the smallest normal subgroup of `G` containing
`N` intersects `K` in exactly `N`.

Source: [D. Osin, *On the universal theory of torsion and lacunary hyperbolic groups*,
Groups – Complexity – Cryptology 1 (2009), no. 2 (arXiv:0903.3978v2, §2, definitions before
Theorem 2.1, pp. 2–3) (not read; unverified)][osin2009universal]. -/
def IsQSubgroup {G : Type*} [Group G] (K : Subgroup G) : Prop :=
  ∀ N : Subgroup K, N.Normal → (normalClosure (N.map K.subtype : Set G)).subgroupOf K = N

end Subgroup
