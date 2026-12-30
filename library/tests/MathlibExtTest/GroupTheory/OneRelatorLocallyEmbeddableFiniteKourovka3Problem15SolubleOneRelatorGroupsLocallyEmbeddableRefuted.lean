/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15SolubleOneRelatorGroupsLocallyEmbeddableRefuted

open MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15Wanted

-- The refutation as stated.
example : ¬ solubleOneRelatorGroupsLocallyEmbeddable :=
  solubleOneRelatorGroupsLocallyEmbeddable_refuted

-- Some derived length, rank and relator give a group that is not locally embeddable.
example : ∃ (k n : ℕ) (r : FreeGroup (Fin n)), ¬ IsLocallyEmbeddableIntoFinite
    (FreeGroup (Fin n) ⧸
      (Subgroup.derivedSeries (FreeGroup (Fin n)) k ⊔ Subgroup.normalClosure {r})) := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact solubleOneRelatorGroupsLocallyEmbeddable_refuted h

-- The family also has locally embeddable members: derived length zero gives the trivial group,
-- so the refutation has to pick a positive derived length.
example (n : ℕ) (r : FreeGroup (Fin n)) : IsLocallyEmbeddableIntoFinite
    (FreeGroup (Fin n) ⧸
      (Subgroup.derivedSeries (FreeGroup (Fin n)) 0 ⊔ Subgroup.normalClosure {r})) := by
  intro M
  refine ⟨Unit, inferInstance, inferInstance, fun _ ↦ (), ?_, fun _ _ _ _ _ ↦ rfl⟩
  intro x _ y _ _
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  exact QuotientGroup.eq.2 (Subgroup.mem_sup_left (by simp))
