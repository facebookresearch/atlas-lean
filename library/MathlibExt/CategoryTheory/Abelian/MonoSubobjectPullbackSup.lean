/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.EpiSubobjectCorrespondence

/-!
# Restriction to a containing subobject

Pullback along a subobject arrow identifies each contained subobject with its
inclusion into the larger subobject. The chosen pullback projection is an
isomorphism, and restriction preserves suprema of contained subobjects.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Subobject

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] {X : C} {ι : Type w}

omit [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] in
/-- Pulling a contained subobject back along the larger subobject's original
arrow gives its original ofLE inclusion as a subobject of the larger object. -/
theorem pullback_obj_ofLE (Y A : Subobject X) (hA : A ≤ Y) :
    (Subobject.pullback Y.arrow).obj A = Subobject.mk (Subobject.ofLE A Y hA) := by
  have h : IsPullback (𝟙 (A : C)) (Subobject.ofLE A Y hA) A.arrow Y.arrow :=
    IsPullback.of_horiz_isIso_mono
      ⟨by simp only [Category.id_comp, Subobject.ofLE_arrow]⟩
  simpa only [Subobject.mk_arrow] using Subobject.pullback_obj_mk h

omit [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] in
/-- The actual pullback projection onto a contained subobject is an isomorphism. -/
theorem pullbackπ_isIso_of_le (Y A : Subobject X) (hA : A ≤ Y) :
    IsIso (Subobject.pullbackπ Y.arrow A) := by
  let s := Subobject.isPullback Y.arrow A
  let t := s.lift (𝟙 (A : C)) (Subobject.ofLE A Y hA)
    (by simp only [Category.id_comp, Subobject.ofLE_arrow])
  have ht : t ≫ Subobject.pullbackπ Y.arrow A = 𝟙 _ := s.lift_fst _ _ _
  letI : Epi (Subobject.pullbackπ Y.arrow A) := epi_of_epi_fac ht
  letI : Mono (Subobject.pullbackπ Y.arrow A) := s.mono_fst_of_mono
  exact isIso_of_mono_of_epi _

omit [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] in
/-- The actual native pullback of a contained subobject identifies with that original subobject. -/
def pullbackContainedIso (Y A : Subobject X) (hA : A ≤ Y) :
    ((Subobject.pullback Y.arrow).obj A : C) ≅ (A : C) := by
  letI := pullbackπ_isIso_of_le Y A hA
  exact asIso (Subobject.pullbackπ Y.arrow A)

omit [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] in
/-- The identification of the pullback with the contained subobject commutes with the maps into the
ambient object. -/
@[reassoc (attr := simp)]
theorem pullbackContainedIso_arrow (Y A : Subobject X) (hA : A ≤ Y) :
    (pullbackContainedIso Y A hA).hom ≫ A.arrow =
      ((Subobject.pullback Y.arrow).obj A).arrow ≫ Y.arrow :=
  (Subobject.isPullback Y.arrow A).w

/-- Pullback along the larger subobject's original arrow preserves the union
of subobjects all contained in that same larger subobject. -/
theorem pullback_iSup_of_le (Y : Subobject X) (A : ι → Subobject X) (hA : ∀ i, A i ≤ Y) :
    (Subobject.pullback Y.arrow).obj (⨆ i, A i) =
      ⨆ i, (Subobject.pullback Y.arrow).obj (A i) := by
  have hinj : Function.Injective (Subobject.«exists» Y.arrow).obj := by
    intro U V h
    exact le_antisymm
      ((Subobject.exists_le_exists_iff_of_mono Y.arrow U V).1 h.le)
      ((Subobject.exists_le_exists_iff_of_mono Y.arrow V U).1 h.ge)
  have hY : Subobject.mk Y.arrow = Y := Subobject.mk_arrow Y
  have himage (B : Subobject X) (hB : B ≤ Y) :
      (Subobject.«exists» Y.arrow).obj ((Subobject.pullback Y.arrow).obj B) = B := by
    have hInf : B ⊓ Subobject.mk Y.arrow = B ⊓ Y :=
      congrArg (fun T : Subobject X => B ⊓ T) hY
    exact (Subobject.exists_pullback_eq_inf_of_mono Y.arrow B).trans
      (hInf.trans (inf_eq_left.2 hB))
  apply hinj
  rw [himage (⨆ i, A i) (iSup_le hA), Subobject.exists_iSup]
  exact iSup_congr (fun i => (himage (A i) (hA i)).symm)

end CategoryTheory.Subobject
