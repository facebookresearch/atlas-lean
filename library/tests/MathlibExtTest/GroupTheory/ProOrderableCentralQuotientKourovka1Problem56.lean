/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProOrderableCentralQuotientKourovka1Problem56

/-!
# Tests for pro-orderability modulo the centre

Extract the group and an obstructed cone from the refutation. Check also the degenerate case
where every element is the identity and every partial order is already total.
-/

open MathlibExt.GroupTheory.ProOrderableCentralQuotientKourovka1Problem56Wanted

example : ∃ (G : Type) (_ : Group G), (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
    IsProOrderable (G ⧸ Subgroup.center G) ∧ ∃ P : Set G, IsPartialOrderCone P ∧
      ∀ Q : Set G, IsPartialOrderCone Q → P ⊆ Q → ∃ x : G, x ∉ Q ∧ x⁻¹ ∉ Q := by
  have h := proOrderableModCentreImpliesProOrderable_refuted
  unfold proOrderableModCentreImpliesProOrderable at h
  push Not at h
  obtain ⟨G, i, ht, hq, hn⟩ := h
  unfold IsProOrderable at hn
  push Not at hn
  obtain ⟨P, hp, hn⟩ := hn
  refine ⟨G, i, ht, hq, P, hp, fun Q hQ hsub => ?_⟩
  by_contra! he
  exact hn Q hQ (fun x => or_iff_not_imp_left.mpr (he x)) hsub

example (G : Type) [Group G] [Subsingleton G] : IsProOrderable G := by
  intro P hP
  exact ⟨P, hP, fun x => Or.inl (Subsingleton.elim (1 : G) x ▸ hP.1), Set.Subset.rfl⟩
