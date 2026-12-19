/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InternalDirectProduct

open scoped Pointwise
open MathlibExt.GroupTheory.InternalDirectProduct

variable {G : Type*} [Group G]

example (H K : Subgroup G) (e : H × K ≃* G)
    (he : ∀ a : H, ∀ b : K, e (a, b) = (a : G) * (b : G)) :
    H.Normal ∧ K.Normal :=
  ((exists_mulEquiv_prod_iff H K).mp ⟨e, he⟩).2.2

private abbrev leftFactor (A B : Type*) [Group A] [Group B] : Subgroup (A × B) :=
  (MonoidHom.snd A B).ker

private abbrev rightFactor (A B : Type*) [Group A] [Group B] : Subgroup (A × B) :=
  (MonoidHom.fst A B).ker

-- The construction recovers mixed coordinates in a product of arbitrary, possibly nonabelian groups.
example {A B : Type*} [Group A] [Group B] (a : A) (b : B) :
    ∃ e : leftFactor A B × rightFactor A B ≃* A × B,
      e (⟨(a, 1), rfl⟩, ⟨(1, b), rfl⟩) = (a, b) := by
  have hcover : (leftFactor A B : Set (A × B)) * (rightFactor A B : Set (A × B)) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨x, y⟩
    exact Set.mem_mul.mpr ⟨(x, 1), rfl, (1, y), rfl, by simp⟩
  have hdis : Disjoint (leftFactor A B) (rightFactor A B) := by
    rw [disjoint_iff_inf_le]
    intro p hp
    exact Subgroup.mem_bot.mpr (Prod.ext hp.2 hp.1)
  obtain ⟨e, he⟩ := (exists_mulEquiv_prod_iff _ _).mpr ⟨hcover, hdis, inferInstance, inferInstance⟩
  exact ⟨e, by rw [he]; change (a, 1) * (1, b) = (a, b); simp⟩

-- Normality and coverage alone do not suffice: two identical full factors overlap.
example [Nontrivial G] :
    ¬ ∃ e : (⊤ : Subgroup G) × (⊤ : Subgroup G) ≃* G,
      ∀ a b, e (a, b) = (a : G) * (b : G) := by
  rintro ⟨e, he⟩
  have h := ((exists_mulEquiv_prod_iff _ _).mp ⟨e, he⟩).2.1
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (Subgroup.mem_bot.mp ((disjoint_iff_inf_le.mp h) ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩))
