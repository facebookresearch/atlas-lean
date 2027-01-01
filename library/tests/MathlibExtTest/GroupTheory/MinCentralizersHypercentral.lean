/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MinCentralizersHypercentral

open MathlibExt.GroupTheory.MinCentralizerHypercentralKourovka13Problem16Wanted

-- No finiteness assumption is needed: a commutative group has just one centralizer.
example (G : Type) [CommGroup G] : IsHypercentral G := by
  apply locallyNilpotentMinCentralizersHypercentral_holds G (fun _ _ ↦ inferInstance)
  have h (s : Set G) : Subgroup.centralizer s = ⊤ :=
    top_unique fun x _ y _ ↦ mul_comm y x
  refine ⟨fun ⟨H, s, hs⟩ ↦ Acc.intro _ ?_⟩
  rintro ⟨K, t, ht⟩ hlt
  exact (lt_irrefl (⊤ : Subgroup G) (by simpa only [ht, hs, h] using (show K < H from hlt))).elim

-- The conclusion supplies an actual nonidentity central element of every nontrivial quotient.
example (G : Type) [Group G] (hl : IsLocallyNilpotent G) (hm : HasMinCentralizers G)
    (N : Subgroup G) [N.Normal] (hn : N ≠ ⊤) : Subgroup.center (G ⧸ N) ≠ ⊥ := by
  obtain ⟨x, hx, h⟩ := locallyNilpotentMinCentralizersHypercentral_holds G hl hm N inferInstance hn
  have hc : x ∈ Subgroup.upperCentralSeriesStep N := h
  rw [Subgroup.upperCentralSeriesStep_eq_comap_center, Subgroup.mem_comap] at hc
  intro he
  rw [he, Subgroup.mem_bot, QuotientGroup.coe_mk', QuotientGroup.eq_one_iff] at hc
  exact hx hc
