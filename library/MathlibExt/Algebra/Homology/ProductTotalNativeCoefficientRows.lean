/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeCoefficientColumnReaders
public import MathlibExt.Algebra.Homology.ProductTotalNativeFirstPageRow
public import MathlibExt.Algebra.Homology.FirstPageRowHomologyNaturality
import Mathlib.Tactic

/-! # Naturality of the original integer first-page rows -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v uJ vJ

variable {C : Type u} [Category.{v} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J]
  (M : J ⥤ HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  [∀ j, (M.obj j).HasTotal (.down ℤ)]

/-- The original flipped homology rows carry the actual bicomplex coefficient maps. -/
def productTotalOriginalColumnHomologyCoefficientFunctor (q : ℤ) :
    Jᵒᵖ ⥤ CochainComplex C ℤ where
  obj j := productTotalOriginalColumnHomologyRow (M.obj (Opposite.unop j)) q
  map f := (HomologicalComplex.unopFunctor C (.down ℤ)).map
    (verticalHomologyComplexMapOfShapes
      ((flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ)).map (M.map f.unop)) q).op
  map_id j := by
    simp [verticalHomologyComplexMapOfShapes_id]
  map_comp f g := by
    simp [Functor.map_comp, verticalHomologyComplexMapOfShapes_comp]

variable (hneg : ∀ j i r, r < 0 → IsZero (((M.obj j).X i).X r))

/-- The actual native first-page row coefficient maps are restrictions of the native
spectral-sequence coefficient maps. -/
def productTotalNativeFirstPageRowCoefficientFunctor (q : ℤ) :
    Jᵒᵖ ⥤ CochainComplex C ℤ :=
  productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg ⋙
    SpectralSequence.pageFunctor C
      (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 1 (by omega) ⋙
    (productTotalFirstPageRowEmbedding q).restrictionFunctor C

private theorem coefficientRow_homologyUnop_naturality
    {K L : ChainComplex Cᵒᵖ ℤ} (f : K ⟶ L) (q : ℤ) :
    homologyMap ((HomologicalComplex.unopFunctor C (.down ℤ)).map f.op) q ≫
        (homologyUnop K q).hom =
      (homologyUnop L q).hom ≫ (homologyMap f q).unop := by
  let g := (HomologicalComplex.unopFunctor C (.down ℤ)).map f.op
  have h := homologyOp_hom_naturality g q
  simpa [g, homologyUnop] using (congrArg Quiver.Hom.unop h).symm

/-- The actual native first-page row is naturally the original flipped homology row,
for arbitrary noninvertible coefficient arrows. -/
def productTotalNativeFirstPageRowOriginalNatIso (q : ℤ) :
    productTotalNativeFirstPageRowCoefficientFunctor M hneg q ≅
      productTotalOriginalColumnHomologyCoefficientFunctor M q :=
  NatIso.ofComponents
    (fun j => productTotalNativeFirstPageRowOriginalIso (M.obj (Opposite.unop j))
      (hneg (Opposite.unop j)) q)
    (by
      intro j k f
      ext p
      cases p with
      | ofNat p =>
          have h := productTotalNativeFirstPageOriginalRowIso_coefficient M hneg f p q
          have hn := coefficientRow_homologyUnop_naturality
            (((flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ)).map (M.map f.unop)).f (p : ℤ)) q
          simp only [productTotalNativeFirstPageRowCoefficientFunctor,
            productTotalOriginalColumnHomologyCoefficientFunctor,
            productTotalNativeFirstPageRowOriginalIso, Functor.comp_map,
            HomologicalComplex.comp_f, productTotalNativeFirstPageRowOriginalTermIso,
            Iso.trans_hom, Category.assoc]
          rw [reassoc_of% h, hn]
      | negSucc p =>
          exact (productTotalNativeFirstPageRow_negative (M.obj (Opposite.unop j))
            (hneg (Opposite.unop j)) (Int.negSucc p) q (by omega)).eq_of_src _ _)

/-- The original fixed-row homology reader commutes with the actual native page-two map. -/
theorem productTotalNativeFirstPageRowSecondPageIso_coefficient
    {j k : Jᵒᵖ} (f : j ⟶ k) (p q : ℤ) :
    homologyMap ((productTotalNativeFirstPageRowCoefficientFunctor M hneg q).map f) p ≫
        (productTotalNativeFirstPageRowSecondPageIso (M.obj (Opposite.unop k))
          (hneg (Opposite.unop k)) p q).hom =
      (productTotalNativeFirstPageRowSecondPageIso (M.obj (Opposite.unop j))
          (hneg (Opposite.unop j)) p q).hom ≫
        (((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).map f).hom
          2 (by omega)).f (p, q) := by
  let φ := ((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).map f).hom
    1 (by omega)
  have h := firstPageRowHomologyIso_naturality φ p q
  dsimp only [firstPageRowHomologyIso] at h
  simp only [productTotalNativeFirstPageRowSecondPageIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% h]
  exact congrArg
    (fun g => (firstPageRowHomologyIso
      (((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).obj j).page 1)
      p q).hom ≫ g)
    (((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).map f).comm
      1 2 (p, q) rfl (by omega))

/-- The actual noninvertible second-page coefficient map is the original column-row
homology map under the constructed original-row reader. -/
theorem productTotalNativeSecondPageOriginalRowHomologyIso_coefficient
    {j k : Jᵒᵖ} (f : j ⟶ k) (p q : ℤ) :
    (((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).map f).hom
        2 (by omega)).f (p, q) ≫
        (productTotalNativeSecondPageOriginalRowHomologyIso (M.obj (Opposite.unop k))
          (hneg (Opposite.unop k)) p q).hom =
      (productTotalNativeSecondPageOriginalRowHomologyIso (M.obj (Opposite.unop j))
          (hneg (Opposite.unop j)) p q).hom ≫
        homologyMap ((productTotalOriginalColumnHomologyCoefficientFunctor M q).map f) p := by
  apply (cancel_epi (productTotalNativeFirstPageRowSecondPageIso (M.obj (Opposite.unop j))
    (hneg (Opposite.unop j)) p q).hom).1
  simp only [productTotalNativeSecondPageOriginalRowHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← reassoc_of% (productTotalNativeFirstPageRowSecondPageIso_coefficient M hneg f p q)]
  simp only [Iso.hom_inv_id_assoc]
  have h := congrArg (fun g => (homologyFunctor C (.up ℤ) p).map g)
    ((productTotalNativeFirstPageRowOriginalNatIso M hneg q).hom.naturality f)
  simpa only [Functor.map_comp, productTotalNativeFirstPageRowOriginalNatIso,
    NatIso.ofComponents_hom_app, Category.assoc] using h

end HomologicalComplex₂
