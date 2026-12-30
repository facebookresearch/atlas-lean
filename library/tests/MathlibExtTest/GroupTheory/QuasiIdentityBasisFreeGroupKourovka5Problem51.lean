/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.QuasiIdentityBasisFreeGroupKourovka5Problem51

/-!
# Models and countermodels for an independent basis in rank two
-/

open MathlibExt.GroupTheory.QuasiIdentityBasisFreeGroupKourovka5Problem51Wanted
open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted

example : ∃ B : Set QuasiIdentity,
    (∀ (G : Type) [Group G], Models B G ↔ Models (quasiTheory (FreeGroup (Fin 2))) G) ∧
    ∀ b ∈ B, ∃ (G : Type) (_ : Group G), Models (B \ {b}) G ∧ ¬ b.HoldsIn G := by
  obtain ⟨B, hB, hi⟩ := nonAbelianFreeGroupQuasiIdentitiesIndependentBasis_holds
    (Fin 2) ⟨0, 1, by decide⟩
  refine ⟨B, ?_, ?_⟩
  · intro G _
    constructor
    · exact fun h q hq ↦ (hB q).mpr hq G h
    · exact fun h b hb ↦ h b ((hB b).mp fun _ _ h' ↦ h' b hb)
  · intro b hb
    by_contra h
    apply hi b hb
    intro G _ hG
    by_contra h'
    exact h ⟨G, inferInstance, hG, h'⟩
