/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.ArtinReesExtensions

/-!
# The Artin–Rees condition and composition with a fully faithful functor

The condition `MathlibExt.ArtinRees.IsArtinReesLocalization` on a functor between abelian categories
is stable under composition with a fully faithful functor whose values on the given objects exhaust
the prescribed objects of its target, up to isomorphism.
-/

@[expose] public noncomputable section

namespace MathlibExt.ArtinRees

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C D D' : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  [Category.{v} D'] {P : ObjectProperty C} {Q : ObjectProperty D} {Q' : ObjectProperty D'}
  {F : C ⥤ D} {F' : C ⥤ D'}

/-- Let `F : C ⥤ D` satisfy `IsArtinReesLocalization P Q F`, let `H : D ⥤ D'` be a fully faithful
functor and let `F'` be isomorphic to `F ⋙ H`. If every object in `Q'` is isomorphic to the image
under `H` of an object in `Q`, then `F'` satisfies `IsArtinReesLocalization P Q' F'`. -/
theorem IsArtinReesLocalization.of_iso_comp (h : IsArtinReesLocalization P Q F) (H : D ⥤ D')
    [H.Full] [H.Faithful] (e : F' ≅ F ⋙ H)
    (hQ : ∀ V', Q' V' → ∃ V, Q V ∧ Nonempty (H.obj V ≅ V')) : IsArtinReesLocalization P Q' F' where
  zero := h.zero
  iso := h.iso
  kernel := h.kernel
  cokernel := h.cokernel
  biprod := h.biprod
  lift_obj V' hV' := by
    obtain ⟨V, hV, ⟨a⟩⟩ := hQ V' hV'
    obtain ⟨A, hA, ⟨b⟩⟩ := h.lift_obj V hV
    exact ⟨A, hA, ⟨e.app A ≪≫ H.mapIso b ≪≫ a⟩⟩
  lift_hom {A B} hA hB φ := by
    let ψ : F.obj A ⟶ F.obj B := H.preimage (e.inv.app A ≫ φ ≫ e.hom.app B)
    have hψ : H.map ψ = e.inv.app A ≫ φ ≫ e.hom.app B := H.map_preimage _
    obtain ⟨N, s, g, hN, hs, hFs, hFg⟩ := h.lift_hom hA hB ψ
    refine ⟨N, s, g, hN, hs, (NatIso.isIso_map_iff e s).mpr (Functor.map_isIso H _), ?_⟩
    have h1 : H.map (F.map g) = H.map (F.map s) ≫ e.inv.app A ≫ φ ≫ e.hom.app B := by
      rw [hFg, H.map_comp, hψ]
    rw [← cancel_mono (e.hom.app B), e.hom.naturality, Functor.comp_map, h1, Category.assoc,
      ← Functor.comp_map, ← e.hom.naturality_assoc, Iso.hom_inv_id_app_assoc]
  avoid {K N} k _ hK hN hz := by
    have hz' : IsZero (F.obj K) := by
      have h1 : IsZero (H.obj (F.obj K)) := hz.of_iso (e.app K).symm
      rw [IsZero.iff_id_eq_zero]
      exact H.map_injective (h1.eq_of_src _ _)
    obtain ⟨N', j, hN', hj, hFj, h1⟩ := h.avoid k hK hN hz'
    exact ⟨N', j, hN', hj, (NatIso.isIso_map_iff e j).mpr (Functor.map_isIso H _), h1⟩

end MathlibExt.ArtinRees
