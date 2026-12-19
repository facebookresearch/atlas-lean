/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CompactElementsClosedKourovka9Problem48
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.ZMod

/-!
# Tests for compact elements

Closedness is specialized to an infinite compact product of two-element groups and to the
infinite discrete group of integers. The integer examples distinguish the compact identity
from a generator with noncompact cyclic closure.
-/

open MathlibExt.GroupTheory.CompactElementsClosedKourovka9Problem48Wanted

section Limits

open Filter Topology

/-- A limit of compact elements is compact, in any totally disconnected locally compact group. -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] {g : G} {u : ℕ → G}
    (hu : Tendsto u atTop (𝓝 g))
    (hc : ∀ n, IsCompact (closure (Subgroup.zpowers (u n) : Set G))) :
    IsCompact (closure (Subgroup.zpowers g : Set G)) :=
  (compactElementsClosed_holds G).mem_of_tendsto hu (Eventually.of_forall hc)

end Limits

section CompactProduct

example : IsClosed {g : ℕ → Multiplicative (ZMod 2) |
    IsCompact (closure (Subgroup.zpowers g : Set (ℕ → Multiplicative (ZMod 2))))} :=
  compactElementsClosed_holds _

example (g : ℕ → Multiplicative (ZMod 2)) :
    IsCompact (closure (Subgroup.zpowers g : Set (ℕ → Multiplicative (ZMod 2)))) :=
  isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)

end CompactProduct

example :
    IsClosed {g : (ℕ → Multiplicative (ZMod 2)) × Multiplicative ℤ |
      IsCompact (closure (Subgroup.zpowers g :
        Set ((ℕ → Multiplicative (ZMod 2)) × Multiplicative ℤ)))} :=
  compactElementsClosed_holds _

section Integers

example : IsClosed {g : Multiplicative ℤ |
    IsCompact (closure (Subgroup.zpowers g : Set (Multiplicative ℤ)))} :=
  compactElementsClosed_holds _

example :
    IsCompact (closure (Subgroup.zpowers (1 : Multiplicative ℤ) : Set (Multiplicative ℤ))) := by
  simp [Subgroup.zpowers_one_eq_bot]

example : ¬IsCompact
    (closure (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) : Set (Multiplicative ℤ))) := by
  have hcyclic : (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) : Set (Multiplicative ℤ)) =
      Set.univ := by
    ext g
    simp only [Set.mem_univ, iff_true]
    refine ⟨g.toAdd, ?_⟩
    apply Multiplicative.ext
    change g.toAdd • (1 : ℤ) = g.toAdd
    simp
  rw [hcyclic, closure_univ]
  intro h
  exact Set.infinite_univ h.finite_of_discrete

end Integers
