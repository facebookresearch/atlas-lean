/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import MathlibExt.Algebra.Homology.CartanEilenberg.NonnegativeResolutionTotal
public import MathlibExt.Algebra.Homology.Embedding.ExtendRestrictionIso

/-!
# Zero-extension of the natural resolution axis in product totals

The mixed integer–natural resolution models extend their natural axis by
zero. The native total identification retains all nonnegative diagonal
summands and is natural in the original bicomplex map. This supplies the
integer-axis total and the negative support needed by the product-tail
coordinate construction for both augmentation comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open scoped CategoryTheory.ProjectiveResolution

universe u v

namespace HomologicalComplex₂

local notation "cZ" => ComplexShape.down ℤ
local notation "cN" => ComplexShape.down ℕ
local notation "e" => ComplexShape.embeddingDownNatToInt

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- Extend the resolution axis and retain the original coefficient degree. -/
abbrev extendResolutionAxis (L : HomologicalComplex₂ C cZ cN) :
    HomologicalComplex₂ C cZ cZ :=
  (((e).extendFunctor C).mapHomologicalComplex cZ).obj L

/-- Apply the same extension to a bicomplex map. -/
abbrev extendResolutionAxisMap {L M : HomologicalComplex₂ C cZ cN} (a : L ⟶ M) :
    extendResolutionAxis L ⟶ extendResolutionAxis M :=
  (((e).extendFunctor C).mapHomologicalComplex cZ).map a

/-- The extended bicomplex has zero terms in negative resolution degree. -/
theorem extendResolutionAxis_isZero_of_neg (L : HomologicalComplex₂ C cZ cN)
    (q p : ℤ) (hp : p < 0) : IsZero (((extendResolutionAxis L).X q).X p) :=
  (L.X q).isZero_extend_X e p
    ((ComplexShape.notMem_range_embeddingDownNatToInt_iff p).2 hp)

/-- The native retained component of the zero extension at each natural degree. -/
def restrictExtendedResolutionRowIso (L : ChainComplex C ℕ) :
    (L.extend e).restriction e ≅ L :=
  (ComplexShape.Embedding.extendFunctorCompRestrictionIso e C).app L

@[reassoc]
lemma restrictExtendedResolutionRowIso_hom_naturality {L M : ChainComplex C ℕ}
    (a : L ⟶ M) :
    HomologicalComplex.restrictionMap (HomologicalComplex.extendMap a e) e ≫
        (restrictExtendedResolutionRowIso M).hom =
      (restrictExtendedResolutionRowIso L).hom ≫ a :=
  (ComplexShape.Embedding.extendFunctorCompRestrictionIso e C).hom.naturality a

/-- Restricting the extended axis recovers the actual mixed bicomplex. -/
def restrictExtendedResolutionAxisIso (L : HomologicalComplex₂ C cZ cN) :
    restrictResolutionAxis (extendResolutionAxis L) ≅ L :=
  HomologicalComplex.Hom.isoOfComponents (fun q => restrictExtendedResolutionRowIso (L.X q))
    (fun q q' _ => (restrictExtendedResolutionRowIso_hom_naturality (L.d q q')).symm)

section Total

variable (L : HomologicalComplex₂ C cZ cN)
  [L.HasTotal cZ] [(extendResolutionAxis L).HasTotal cZ]
  [(restrictResolutionAxis (extendResolutionAxis L)).HasTotal cZ]

/-- The actual total is unchanged by zero-extension of the resolution axis. -/
def extendResolutionTotalIso : L.total cZ ≅ (extendResolutionAxis L).total cZ :=
  (HomologicalComplex₂.total.mapIso (restrictExtendedResolutionAxisIso L) cZ).symm ≪≫
    restrictResolutionTotalIso (extendResolutionAxis L) (extendResolutionAxis_isZero_of_neg L)

@[reassoc]
lemma ι_extendResolutionTotalIso_hom_f (q : ℤ) (p : ℕ) (n : ℤ)
    (h : q + (p : ℤ) = n) :
    L.ιTotal cZ q p n h ≫ (extendResolutionTotalIso L).hom.f n =
      ((L.X q).extendXIso e (show (e).f p = (p : ℤ) from rfl)).inv ≫
        (extendResolutionAxis L).ιTotal cZ q (p : ℤ) n h := by
  let a := (restrictExtendedResolutionAxisIso L).inv
  let b := restrictResolutionTotalIso (extendResolutionAxis L)
    (extendResolutionAxis_isZero_of_neg L)
  change L.ιTotal cZ q p n h ≫ ((HomologicalComplex₂.total.map a cZ).f n ≫ b.hom.f n) = _
  calc
    _ = ((a.f q).f p) ≫ (restrictResolutionAxis (extendResolutionAxis L)).ιTotal cZ q p n h ≫
        b.hom.f n :=
      ιTotal_map_assoc (K := L) (L := restrictResolutionAxis (extendResolutionAxis L))
        (φ := a) (c₁₂ := cZ) q p n h (b.hom.f n)
    _ = ((a.f q).f p) ≫ (extendResolutionAxis L).ιTotal cZ q (p : ℤ) n h :=
      congrArg (fun t => ((a.f q).f p) ≫ t)
        (ι_restrictResolutionTotalIso_hom_f (extendResolutionAxis L)
          (extendResolutionAxis_isZero_of_neg L) q p n h)
    _ = _ := rfl

variable {L} {M : HomologicalComplex₂ C cZ cN}
  [M.HasTotal cZ] [(extendResolutionAxis M).HasTotal cZ]
  [(restrictResolutionAxis (extendResolutionAxis M)).HasTotal cZ]

/-- Native totalization of a comparison commutes with extending the resolution axis. -/
@[reassoc]
theorem extendResolutionTotalIso_hom_naturality (a : L ⟶ M) :
    HomologicalComplex₂.total.map a cZ ≫ (extendResolutionTotalIso M).hom =
      (extendResolutionTotalIso L).hom ≫
        HomologicalComplex₂.total.map (extendResolutionAxisMap a) cZ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro q p h
  let eL := (L.X q).extendXIso e (show (e).f p = (p : ℤ) from rfl)
  let eM := (M.X q).extendXIso e (show (e).f p = (p : ℤ) from rfl)
  let aZ := extendResolutionAxisMap a
  let iL := (extendResolutionAxis L).ιTotal cZ q (p : ℤ) n h
  let iM := (extendResolutionAxis M).ιTotal cZ q (p : ℤ) n h
  let t := (HomologicalComplex₂.total.map aZ cZ).f n
  have hMap : (aZ.f q).f (p : ℤ) = eL.hom ≫ (a.f q).f p ≫ eM.inv :=
    HomologicalComplex.extendMap_f (a.f q) e (show (e).f p = (p : ℤ) from rfl)
  change L.ιTotal cZ q p n h ≫
      ((HomologicalComplex₂.total.map a cZ).f n ≫ (extendResolutionTotalIso M).hom.f n) =
    L.ιTotal cZ q p n h ≫ ((extendResolutionTotalIso L).hom.f n ≫ t)
  calc
    _ = (a.f q).f p ≫ M.ιTotal cZ q p n h ≫ (extendResolutionTotalIso M).hom.f n :=
      ιTotal_map_assoc (K := L) (L := M) (φ := a) (c₁₂ := cZ) q p n h
        ((extendResolutionTotalIso M).hom.f n)
    _ = (a.f q).f p ≫ eM.inv ≫ iM :=
      congrArg (fun s => (a.f q).f p ≫ s) (ι_extendResolutionTotalIso_hom_f M q p n h)
    _ = eL.inv ≫ (aZ.f q).f (p : ℤ) ≫ iM := by
      let g := (a.f q).f p ≫ eM.inv
      have hg : g ≫ iM = eL.inv ≫ (eL.hom ≫ g) ≫ iM :=
        Eq.trans (Iso.inv_hom_id_assoc eL (g ≫ iM)).symm
          (congrArg (fun s => eL.inv ≫ s) (Category.assoc eL.hom g iM).symm)
      exact Eq.trans (Category.assoc ((a.f q).f p) eM.inv iM).symm
        (Eq.trans hg (congrArg (fun s => eL.inv ≫ s ≫ iM) hMap.symm))
    _ = eL.inv ≫ iL ≫ t :=
      congrArg (fun s => eL.inv ≫ s)
        (ιTotal_map (K := extendResolutionAxis L) (L := extendResolutionAxis M)
          (φ := aZ) (c₁₂ := cZ) q (p : ℤ) n h).symm
    _ = _ := Eq.trans (Category.assoc eL.inv iL t).symm
      (ι_extendResolutionTotalIso_hom_f_assoc L q p n h t).symm

end Total
end HomologicalComplex₂

namespace CategoryTheory.ProjectiveResolution

local notation "cZ" => ComplexShape.down ℤ
local notation "cN" => ComplexShape.down ℕ

local instance (L : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cZ) : L.HasTotal cZ := by
  intro n
  infer_instance

/-- Use the integer-axis product coordinates on the original cochain product total. -/
def resolutionProductTotalExtensionIso (L : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN) :
    resolutionProductTotal L ≅ ((extendResolutionAxis L).total cZ).unop :=
  (HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).mapIso
    (Iso.op (extendResolutionTotalIso L).symm)

/-- The same two signed augmentation maps are obtained with the integer-axis charts. -/
@[reassoc]
theorem resolutionProductTotalExtensionIso_hom_naturality
    {L M : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN} (f : L ⟶ M) :
    (HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).map
        (HomologicalComplex₂.total.map f cZ).op ≫
        (resolutionProductTotalExtensionIso L).hom =
      (resolutionProductTotalExtensionIso M).hom ≫
        (HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).map
          (HomologicalComplex₂.total.map (extendResolutionAxisMap f) cZ).op := by
  let V := HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ
  let a := HomologicalComplex₂.total.map f cZ
  let b := HomologicalComplex₂.total.map (extendResolutionAxisMap f) cZ
  let eL := extendResolutionTotalIso L
  let eM := extendResolutionTotalIso M
  have w : a ≫ eM.hom = eL.hom ≫ b := extendResolutionTotalIso_hom_naturality f
  have wInv : eL.inv ≫ a = b ≫ eM.inv := by
    apply (cancel_mono eM.hom).1
    calc
      (eL.inv ≫ a) ≫ eM.hom = eL.inv ≫ (a ≫ eM.hom) := Category.assoc _ _ _
      _ = eL.inv ≫ (eL.hom ≫ b) := congrArg (fun t => eL.inv ≫ t) w
      _ = (eL.inv ≫ eL.hom) ≫ b := (Category.assoc _ _ _).symm
      _ = (𝟙 _) ≫ b := congrArg (fun t => t ≫ b) eL.inv_hom_id
      _ = b := Category.id_comp b
      _ = b ≫ (𝟙 _) := (Category.comp_id b).symm
      _ = b ≫ (eM.inv ≫ eM.hom) := congrArg (fun t => b ≫ t) eM.inv_hom_id.symm
      _ = (b ≫ eM.inv) ≫ eM.hom := (Category.assoc _ _ _).symm
  change V.map a.op ≫ V.map eL.inv.op = V.map eM.inv.op ≫ V.map b.op
  exact Eq.trans (V.map_comp a.op eL.inv.op).symm
    (Eq.trans (congrArg (fun t => V.map t.op) wInv) (V.map_comp eM.inv.op b.op))


/-- Exactness proved on the integer-axis model gives the quasi-isomorphism
of the original mixed-axis comparison. -/
theorem quasiIso_resolutionProductTotal_iff_extendResolutionAxis
    {L M : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN} (f : L ⟶ M) :
    QuasiIso ((HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).map
      (HomologicalComplex₂.total.map f cZ).op) ↔
      QuasiIso ((HomologicalComplex.unopFunctor AddCommGrpCat.{v} cZ).map
        (HomologicalComplex₂.total.map (extendResolutionAxisMap f) cZ).op) :=
  _root_.quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk' _ _ (resolutionProductTotalExtensionIso M)
      (resolutionProductTotalExtensionIso L)
      (resolutionProductTotalExtensionIso_hom_naturality f).symm)

end CategoryTheory.ProjectiveResolution
