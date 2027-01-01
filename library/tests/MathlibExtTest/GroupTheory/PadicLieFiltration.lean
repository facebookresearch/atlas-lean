/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PadicLieFiltration

open scoped ContDiff Manifold

variable {p d : ℕ} [Fact p.Prime] [NeZero d] {G : Type} [Group G] [TopologicalSpace G]
  [ChartedSpace (Fin d → ℚ_[p]) G] [LieGroup 𝓘(ℚ_[p], Fin d → ℚ_[p]) ω G]
  (F : PadicLieFiltration p d G)

/-- Each level is open and normal in the ambient group. -/
example (n : ℕ) : IsOpen (F.level n : Set G) ∧ (F.level n).toSubgroup.Normal :=
  ⟨(F.level n).toOpenSubgroup.isOpen, inferInstance⟩

/-- Some nonidentity element of the first level has its $p$th power in the second. -/
example : ∃ g : G, g ∈ F.level 0 ∧ g ≠ 1 ∧ g ^ p ∈ F.level 1 := by
  have := F.nontrivial
  obtain ⟨g, hg⟩ := exists_ne (1 : F.level 0)
  exact ⟨g, g.property, fun h ↦ hg (Subtype.ext h), (F.mem_iff 0 g).mp g.property⟩

/-- The pro-$p$ index condition applies to subgroups of the first level, not of $G$. -/
example (N : Subgroup (F.level 0)) (hn : N.Normal) (ho : IsOpen (N : Set (F.level 0))) :
    ∃ k : ℕ, N.index = p ^ k :=
  F.proP.2.2.2 N hn ho

/-- Two steps recover the first level from the third by taking $p^2$th powers in $G$. -/
example (g : G) : g ∈ F.level 0 ↔ g ^ (p ^ 2) ∈ F.level 2 :=
  F.mem_iff_pow_mem 0 2 g

/-- Every level lies in the first, including the first itself. -/
example (n : ℕ) : F.level n ≤ F.level 0 :=
  F.antitone (Nat.zero_le n)
