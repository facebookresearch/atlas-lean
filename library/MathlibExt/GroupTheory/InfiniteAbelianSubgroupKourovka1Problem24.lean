/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.SetLike.Fintype
import MathlibExt.GroupTheory.PeriodicGroupInfiniteCentralizerKourovka2Problem75

/-!
# Infinite groups without infinite abelian subgroups

The refutation of Kourovka 2.75 supplies the obstruction: an infinite abelian subgroup
lies in the centralizer of any of its nonidentity elements.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.24 (M. I.
Kargapolov). UnsolvedMath record UM-00700019 (`KOU-1.24`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteAbelianSubgroupKourovka1Problem24Wanted

open MathlibExt.GroupTheory.PeriodicGroupInfiniteCentralizerKourovka2Problem75Wanted

/-- Kourovka 1.24 (M. I. Kargapolov): every infinite group has an infinite abelian subgroup. -/
def infiniteGroupHasInfiniteAbelianSubgroup : Prop :=
  ∀ (G : Type) [Group G], Infinite G →
    ∃ H : Subgroup G, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ (H : Set G).Infinite

/-- **Infinite groups without infinite abelian subgroups.** There is an infinite group in which
every abelian subgroup is finite.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 1.24 (M. I. Kargapolov); resolution: P. S. Novikov and S. I. Adian, Math. USSR-Izv. 2
(1968), 1131-1144, Kourovka Archive, Problem 1.24; every abelian subgroup of the infinite free
Burnside group B(m, n), m ≥ 2, n odd ≥ 4381, is cyclic (Encyclopedia of Mathematics, Burnside
group).
-/
public theorem infiniteGroupHasInfiniteAbelianSubgroup_refuted :
    ¬ infiniteGroupHasInfiniteAbelianSubgroup := by
  intro h
  apply periodicGroupHasInfiniteCentralizer_refuted
  rintro G _ _ ⟨𝓕, h𝓕, -⟩
  have hG : Infinite G := ⟨fun _ => h𝓕 (Set.toFinite 𝓕)⟩
  obtain ⟨H, hcomm, hH⟩ := h G hG
  obtain ⟨g, hg, hne⟩ := hH.exists_notMem_finite (Set.finite_singleton 1)
  refine ⟨g, hne, hH.mono ?_⟩
  intro x hx
  exact Subgroup.mem_centralizer_singleton_iff.mpr (hcomm x hx g hg)

end MathlibExt.GroupTheory.InfiniteAbelianSubgroupKourovka1Problem24Wanted
