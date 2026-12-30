/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BraidGroup.Classification

open MathlibExt.GroupTheory.BraidGroup
open scoped commutatorElement

namespace BraidClassificationTest

/-- The endomorphism of the braid group on four strands that sends the generators to the first, the
second and the first generator. -/
def foldHom : Br 3 →* Br 3 :=
  lift 3 (fun k => if k = 1 then s 3 1 else s 3 0)
    (fun k hk => by
      have h : k = 0 ∨ k = 1 := by omega
      rcases h with rfl | rfl
      · exact s_braid (m := 3) (k := 0) (by decide)
      · exact (s_braid (m := 3) (k := 0) (by decide)).symm)
    (fun i j hij hj => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 2 := by omega
      rfl)

theorem foldHom_mem (x : commutator (Br 3)) : foldHom x ∈ commutator (Br 3) := by
  have h : commutator (Br 3) ≤ (commutator (Br 3)).comap foldHom := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact h x.2

/-- The commutator of two generators. -/
def bracket (i j : ℕ) : commutator (Br 3) :=
  ⟨⁅s 3 i, s 3 j⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩

-- The statement fails on four strands: the endomorphism above is neither trivial nor injective.
example : ¬ ∀ φ : commutator (Br 3) →* commutator (Br 3), φ ≠ 1 → Function.Bijective φ := by
  intro h
  let φ : commutator (Br 3) →* commutator (Br 3) :=
    (foldHom.comp (commutator (Br 3)).subtype).codRestrict _ foldHom_mem
  have f0 : foldHom (s 3 0) = s 3 0 := lift_s (by decide)
  have f1 : foldHom (s 3 1) = s 3 1 := lift_s (by decide)
  have f2 : foldHom (s 3 2) = s 3 0 := lift_s (by decide)
  have n0 : nu 3 (s 3 0) = Equiv.swap 0 1 := nu_s (by decide)
  have n1 : nu 3 (s 3 1) = Equiv.swap 1 2 := nu_s (by decide)
  have n2 : nu 3 (s 3 2) = Equiv.swap 2 3 := nu_s (by decide)
  have h1 : (φ (bracket 0 1) : Br 3) = ⁅s 3 0, s 3 1⁆ := by
    change foldHom ⁅s 3 0, s 3 1⁆ = _
    rw [map_commutatorElement, f0, f1]
  have h2 : (φ (bracket 2 1) : Br 3) = ⁅s 3 0, s 3 1⁆ := by
    change foldHom ⁅s 3 2, s 3 1⁆ = _
    rw [map_commutatorElement, f1, f2]
  have hne : φ ≠ 1 := fun h0 => by
    rw [h0] at h1
    have h3 := congrArg (nu 3) h1
    rw [map_commutatorElement, n0, n1, MonoidHom.one_apply, Subgroup.coe_one, map_one] at h3
    exact absurd (DFunLike.congr_fun h3 0) (by decide)
  have h4 : bracket 0 1 = bracket 2 1 := (h φ hne).1 (Subtype.ext (h1.trans h2.symm))
  have h5 : nu 3 ⁅s 3 0, s 3 1⁆ = nu 3 ⁅s 3 2, s 3 1⁆ := congrArg (fun x => nu 3 x.1) h4
  rw [map_commutatorElement, map_commutatorElement, n0, n1, n2] at h5
  exact absurd (DFunLike.congr_fun h5 0) (by decide)

-- On five strands there are nontrivial endomorphisms, such as the identity.
example : MonoidHom.id (commutator (Br 4)) ≠ 1 := fun h => by
  have h1 : (⁅s 4 0, s 4 1⁆ : Br 4) = 1 := congrArg Subtype.val (DFunLike.congr_fun h
    ⟨⁅s 4 0, s 4 1⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩)
  have h2 := congrArg (nu 4) h1
  rw [map_commutatorElement, nu_s (by decide), nu_s (by decide), map_one] at h2
  exact absurd (DFunLike.congr_fun h2 0) (by decide)

-- Conjugation by a braid is one of the endomorphisms in the classification.
example (g : Br 4) : ∃ θ : Br 4 ≃* Br 4, (∀ x ∈ Ga 4, g * x * g⁻¹ = θ x) ∧
    ∀ x, θ x ∈ Ga 4 ↔ x ∈ Ga 4 :=
  ⟨MulAut.conj g, fun _ _ => rfl, fun _ => conj_mem_Ga g⟩

end BraidClassificationTest
