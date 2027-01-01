/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Int.Order.Units
import MathlibExt.GroupTheory.AugmentationIdealSummandFreeFactorKourovka5Problem28

/-!
# Tests for direct summands of the augmentation ideal and free factors (Kourovka Problem 5.28)
-/

open MathlibExt.GroupTheory.AugmentationIdealSummandFreeFactorKourovka5Problem28Wanted
open MathlibExt.GroupTheory.GroupRingRightIdealShared

/-- The hypotheses hold for the whole group, with trivial second summand. -/
example (G : Type) [Group G] (hG : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) :
    ∃ K : Subgroup G, Function.Bijective
      (Monoid.Coprod.lift (⊤ : Subgroup G).subtype K.subtype) :=
  augmentationSummandFreeFactor_holds G ⊤ (fun g _ => hG g)
    ⟨⊥, disjoint_bot_right, by simp⟩

/-- The hypotheses hold for the trivial subgroup, with trivial first summand. -/
example (G : Type) [Group G] : ∃ K : Subgroup G, Function.Bijective
    (Monoid.Coprod.lift (⊥ : Subgroup G).subtype K.subtype) := by
  have h : augmentationRightIdeal ((⊥ : Subgroup G) : Set G) = ⊥ := by
    simp [augmentationRightIdeal, MonoidAlgebra.one_def]
  exact augmentationSummandFreeFactor_holds G ⊥
    (fun g hg h1 => absurd (Subgroup.mem_bot.1 hg) h1)
    ⟨augmentationRightIdeal Set.univ, h ▸ disjoint_bot_left, by rw [h, bot_sup_eq]⟩

/-- If every nontrivial element of a group has a nontrivial power in a proper torsion-free subgroup,
the right ideal of this subgroup is not a direct summand of the augmentation ideal. -/
private theorem sup_ne_of_pow_mem {G : Type} [Group G] (H : Subgroup G)
    (hH : ∀ h ∈ H, h ≠ 1 → ¬ IsOfFinOrder h) (hne : H ≠ ⊤)
    (hpow : ∀ g : G, g ≠ 1 → ∃ n : ℕ, g ^ n ≠ 1 ∧ g ^ n ∈ H)
    (M : Submodule (MonoidAlgebra ℤ G)ᵐᵒᵖ (MonoidAlgebra ℤ G))
    (hM : Disjoint (augmentationRightIdeal (H : Set G)) M) :
    augmentationRightIdeal (H : Set G) ⊔ M ≠ augmentationRightIdeal (Set.univ : Set G) := by
  intro hsup
  obtain ⟨K, hinj, hsurj⟩ := augmentationSummandFreeFactor_holds G H hH ⟨M, hM, hsup⟩
  have hK : ∀ k ∈ K, k = 1 := by
    intro k hk
    by_contra hk1
    obtain ⟨n, hn1, hn⟩ := hpow k hk1
    have h : (Monoid.Coprod.inl ⟨k ^ n, hn⟩ : Monoid.Coprod H K) =
        Monoid.Coprod.inr ⟨k ^ n, pow_mem hk n⟩ := hinj (by simp)
    have h' := congrArg (Monoid.Coprod.lift (MonoidHom.id H) (1 : K →* H)) h
    simp only [Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr, MonoidHom.id_apply,
      MonoidHom.one_apply] at h'
    exact hn1 (congrArg Subtype.val h')
  refine hne ((Subgroup.eq_top_iff' H).2 fun g => ?_)
  have hr : H ⊔ K = ⊤ := by
    rw [← H.range_subtype, ← K.range_subtype, ← Monoid.Coprod.range_lift]
    exact MonoidHom.range_eq_top.2 hsurj
  have hKH : H ⊔ K ≤ H := sup_le le_rfl fun k hk => hK k hk ▸ one_mem H
  exact hKH (hr ▸ Subgroup.mem_top g)

/-- In the integral group ring of the infinite cyclic group, the right ideal of the subgroup of
index `2` is not a direct summand of the augmentation ideal. -/
example (M : Submodule (MonoidAlgebra ℤ (Multiplicative ℤ))ᵐᵒᵖ
    (MonoidAlgebra ℤ (Multiplicative ℤ)))
    (hM : Disjoint (augmentationRightIdeal
      (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) : Set (Multiplicative ℤ))) M) :
    augmentationRightIdeal
      (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) : Set (Multiplicative ℤ)) ⊔ M ≠
        augmentationRightIdeal Set.univ := by
  have htf : ∀ g : Multiplicative ℤ, g ≠ 1 → ¬ IsOfFinOrder g := by
    intro g hg h
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h2 : (n : ℤ) * g.toAdd = 0 := by simpa using congrArg Multiplicative.toAdd h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · omega
    · exact hg (Multiplicative.toAdd.injective (by simpa using h3))
  refine sup_ne_of_pow_mem _ (fun g _ => htf g) ?_ ?_ M hM
  · intro h
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) :=
      h ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
    have h2 : k * 2 = 1 := by simpa using congrArg Multiplicative.toAdd hk
    omega
  · refine fun g hg => ⟨2, fun h => htf g hg (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h⟩),
      Subgroup.mem_zpowers_iff.2 ⟨g.toAdd, ?_⟩⟩
    refine Multiplicative.toAdd.injective ?_
    simp [mul_comm]
