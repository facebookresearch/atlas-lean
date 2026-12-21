/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Transport.IsoWords
public import MathlibExt.CategoryTheory.Transport.IsoWordCancellation

@[expose] public section

/-! # Replacing an actual complete region at its unchanged chronological position -/

noncomputable section

namespace CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C]

/-- A complete region may expand inside a whole word, retaining the entire «prefix» and suffix. -/
theorem isTransportedIsoWord_refine_at {a b : C} (E : a ≅ b)
    («prefix» suffix replacement : List (IsoWordRegion C)) (R : IsoWordRegion C)
    (hE : IsTransportedIsoWord E («prefix» ++ R :: suffix))
    (hR : IsTransportedIsoWord R.2.2 replacement) :
    IsTransportedIsoWord E («prefix» ++ replacement ++ suffix) := by
  induction «prefix» generalizing a b with
  | nil =>
      rcases hE with ⟨p, tail, hE, hTail⟩
      rw [hE]
      simpa only [List.nil_append, List.append_assoc] using
        isTransportedIsoWord_trans (eqToIso p) (R.2.2 ≪≫ tail)
          (isTransportedIsoWord_empty _ (isEqualityTransport_eqToIso p))
          (isTransportedIsoWord_trans R.2.2 tail hR hTail)
  | cons Q «prefix» ih =>
      rcases hE with ⟨p, tail, hE, hTail⟩
      refine ⟨p, tail, hE, ?_⟩
      exact ih tail hTail

/-- Replace a nonempty complete local word by another word of that
same whole Iso, preserving the actual global prefix, suffix and all equality corridors. -/
theorem isTransportedIsoWord_refine_nonempty_at {a b c d : C} (E : a ≅ b) (U : c ≅ d)
    («prefix» region suffix replacement : List (IsoWordRegion C))
    (hne : region ≠ [])
    (hE : IsTransportedIsoWord E («prefix» ++ region ++ suffix))
    (hOld : IsTransportedIsoWord U region)
    (hNew : IsTransportedIsoWord U replacement) :
    IsTransportedIsoWord E («prefix» ++ replacement ++ suffix) := by
  induction «prefix» generalizing a b with
  | nil =>
      cases region with
      | nil => exact False.elim (hne rfl)
      | cons Q region =>
          rcases hE with ⟨pE, tailE, eE, hTailE⟩
          rcases hOld with ⟨pU, tailU, eU, hTailU⟩
          let L : a ≅ c := eqToIso pE ≪≫ (eqToIso pU).symm
          let R : d ≅ b := tailU.symm ≪≫ tailE
          have hL : IsEqualityTransport L :=
            isEqualityTransport_trans (isEqualityTransport_eqToIso pE)
              (isEqualityTransport_symm (isEqualityTransport_eqToIso pU))
          have hR : IsTransportedIsoWord R suffix :=
            isTransportedIsoWord_cancel_prefix tailU tailE region suffix hTailU hTailE
          have hWhole : E = L ≪≫ U ≪≫ R := by
            dsimp only [L, R]
            rw [eE, eU]
            apply Iso.ext
            simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
              Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
          rw [hWhole]
          simpa only [List.nil_append] using
            isTransportedIsoWord_trans L (U ≪≫ R) (isTransportedIsoWord_empty L hL)
              (isTransportedIsoWord_trans U R hNew hR)
  | cons Q «prefix» ih =>
      rcases hE with ⟨p, tail, eE, hTail⟩
      refine ⟨p, tail, eE, ?_⟩
      exact ih tail hTail

end CategoryTheory
