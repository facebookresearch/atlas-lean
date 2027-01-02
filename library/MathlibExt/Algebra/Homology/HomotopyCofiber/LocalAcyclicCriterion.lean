/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.LocalHomology
public import MathlibExt.Algebra.Homology.HomotopyCofiberConnecting

/-!
# Two adjacent connecting maps detect one cofiber homology degree

The native long exact sequence of the cofiber short exact sequence places one
cofiber homology object between the next and current connecting maps. That object
is zero exactly when the next connecting map is epic and the current connecting
map is monic. This criterion is local in the two adjacent degrees. The current
connecting map is the published signed-shift homology chart followed by the
original homology map, so its monicity is exactly monicity of that original map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ} (φ : A ⟶ B) (i : ℤ)

/-- Vanishing in one cofiber degree is detected by the two adjacent native connecting maps. -/
theorem isZero_homology_iff_adjacent_connecting :
    IsZero ((homotopyCofiber φ).homology i) ↔
      Epi ((cofiberSequence_shortExact φ).δ (i + 1) i
        (by simp [ComplexShape.down_Rel])) ∧
      Mono ((cofiberSequence_shortExact φ).δ i (i - 1)
        (by simp [ComplexShape.down_Rel])) := by
  let S := cofiberSequence φ
  let hS := cofiberSequence_shortExact φ
  constructor
  · intro hz
    have hg : homologyMap S.f i = 0 := hz.eq_of_tgt _ _
    have hf : homologyMap S.g i = 0 := hz.eq_of_src _ _
    exact ⟨((ShortComplex.mk _ _ (hS.δ_comp (i + 1) i
        (by simp [ComplexShape.down_Rel]))).exact_iff_epi hg).1
          (hS.homology_exact₁ (i + 1) i (by simp [ComplexShape.down_Rel])),
      ((ShortComplex.mk _ _ (hS.comp_δ i (i - 1)
        (by simp [ComplexShape.down_Rel]))).exact_iff_mono hf).1
          (hS.homology_exact₃ i (i - 1) (by simp [ComplexShape.down_Rel]))⟩
  · rintro ⟨he, hm⟩
    have hNext : (ComplexShape.down ℤ).Rel (i + 1) i := by simp [ComplexShape.down_Rel]
    have hPrev : (ComplexShape.down ℤ).Rel i (i - 1) := by simp [ComplexShape.down_Rel]
    haveI : Epi (hS.δ (i + 1) i hNext) := he
    haveI : Mono (hS.δ i (i - 1) hPrev) := hm
    have hf : homologyMap S.f i = 0 := by
      apply (cancel_epi (hS.δ (i + 1) i hNext)).1
      rw [hS.δ_comp, Limits.comp_zero]
    have hg : homologyMap S.g i = 0 := by
      apply (cancel_mono (hS.δ i (i - 1) hPrev)).1
      rw [hS.comp_δ, Limits.zero_comp]
    haveI : Mono (homologyMap S.g i) :=
      ((ShortComplex.mk (homologyMap S.f i) (homologyMap S.g i)
        (by rw [← homologyMap_comp, S.zero, homologyMap_zero])).exact_iff_mono hf).1
          (hS.homology_exact₂ i)
    change IsZero (S.X₂.homology i)
    apply (IsZero.iff_id_eq_zero (S.X₂.homology i)).2
    apply (cancel_mono (homologyMap S.g i)).1
    simpa only [Category.id_comp, Limits.zero_comp] using hg

/-- The current connecting map is monic exactly when the original preceding homology map is. -/
theorem connecting_mono_iff :
    Mono ((cofiberSequence_shortExact φ).δ i (i - 1)
      (by simp [ComplexShape.down_Rel])) ↔ Mono (homologyMap φ (i - 1)) := by
  rw [cofiberSequence_δ]
  haveI : IsIso (cofiberShiftHomologyIso A i).hom :=
    Iso.isIso_hom (cofiberShiftHomologyIso A i)
  exact mono_comp_iff_of_isIso (cofiberShiftHomologyIso A i).hom
    (homologyMap φ (i - 1))

/-- A nonmonic original preceding homology map forces this cofiber homology degree to be nonzero. -/
theorem not_isZero_homology_of_not_mono
    (h : ¬ Mono (homologyMap φ (i - 1))) : ¬ IsZero ((homotopyCofiber φ).homology i) := by
  intro hz
  exact h ((connecting_mono_iff φ i).1
    ((isZero_homology_iff_adjacent_connecting φ i).1 hz).2)

/-- One epic next connecting map and a monic original preceding map annihilate this cofiber
degree. -/
theorem isZero_homology_of_adjacent
    (he : Epi ((cofiberSequence_shortExact φ).δ (i + 1) i
      (by simp [ComplexShape.down_Rel]))) (hm : Mono (homologyMap φ (i - 1))) :
    IsZero ((homotopyCofiber φ).homology i) :=
  (isZero_homology_iff_adjacent_connecting φ i).2
    ⟨he, (connecting_mono_iff φ i).2 hm⟩

end HomologicalComplex.CofiberCoefficients
