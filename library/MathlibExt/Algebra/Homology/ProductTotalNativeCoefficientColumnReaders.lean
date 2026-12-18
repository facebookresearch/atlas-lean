/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeCoefficientDiagrams
public import MathlibExt.Algebra.Homology.SpectralObject.FirstPageMapNaturality
public import MathlibExt.Algebra.Homology.ProductTotalOneBandHomologyReader
import Mathlib.Tactic

/-! # Original column readers under the actual noninvertible coefficient maps -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex₂

universe u v uJ vJ

variable {C : Type u} [Category.{v} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J]
  (M : J ⥤ HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  [∀ j, (M.obj j).HasTotal (.down ℤ)]
  (hneg : ∀ j i r, r < 0 → IsZero (((M.obj j).X i).X r))

local notation "K" => productTotalCoefficientComplexFunctor M
local notation "X" => productTotalCoefficientCellFunctor M
local notation "F" j => productTotalNativeTailFunctor (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j))
local notation "A" j p => productTotalOneBand (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j)) p
local notation "e" j p n => productTotalOneBandTermIso (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j)) p n
local notation "q" j p => productTotalTailIntervalQuotientIso (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j)) (mk₁ (productTotalAdjacentLowerArrow p))
local notation "η" f => (productTotalNativeTailCoefficientDiagramFunctor M hneg).map f
local notation "φ" j p => productTotalNativeBandColumnShiftIso (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j)) p

/-- The coefficient map on an original one-column band is the actual interval quotient map. -/
def productTotalNativeOneBandCoefficientMap {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℕ) :
    A j p ⟶ A k p :=
  (q j p).inv ≫ (intervalQuotientNatTrans (η f)).app
    (mk₁ (productTotalAdjacentLowerArrow p)) ≫ (q k p).hom

/-- The coefficient column map is the original flipped bicomplex map, after unop. -/
def productTotalNativeOriginalColumnCoefficientMap {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℕ) :
    productTotalOriginalColumn (M.obj (Opposite.unop j)) p ⟶
      productTotalOriginalColumn (M.obj (Opposite.unop k)) p :=
  (HomologicalComplex.unopFunctor C (.down ℤ)).map
    (((flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ)).map (M.map f.unop)).f (p : ℤ)).op

/-- The actual quotient coefficient map retains the original upper-tail coefficient map. -/
theorem productTotalNativeOneBandCoefficientMap_π {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℕ) :
    cokernel.π ((F j).map (productTotalAdjacentLowerArrow p)) ≫ (q j p).hom ≫
        productTotalNativeOneBandCoefficientMap M hneg f p =
      (η f).app ((p : ℤ) : OrderDual ℤ) ≫
        cokernel.π ((F k).map (productTotalAdjacentLowerArrow p)) ≫ (q k p).hom := by
  simp only [productTotalNativeOneBandCoefficientMap, Category.assoc,
    Iso.hom_inv_id_assoc, intervalQuotientNatTrans_π_assoc]

/-- The original one-column quotient retains its actual total cell projection. -/
theorem productTotalNativeOneBandCoefficient_projection_coordinate (j : Jᵒᵖ) (p : ℕ) (n : ℤ) :
    letI : ∀ (j : Jᵒᵖ) (i : ℤ), HasProduct (X.obj j i) :=
      fun j i => productTotalNatHasProduct (M.obj (Opposite.unop j))
        (hneg (Opposite.unop j)) i
    (cokernel.π ((F j).map (productTotalAdjacentLowerArrow p))).f n ≫ (q j p).hom.f n ≫
        (e j p n).hom =
      (kernel.ι (countableProductPrefixProjection (K.obj j) (X.obj j)
        (productTotalNatTermIso (M.obj (Opposite.unop j)) (hneg (Opposite.unop j)))
        (productTotalNatDiagonal (M.obj (Opposite.unop j)))
        (productTotalNatEarlier (M.obj (Opposite.unop j)))
        (productTotalNatDifferential_rows (M.obj (Opposite.unop j))
          (hneg (Opposite.unop j))) p)).f n ≫
        productTotalNatProjection (M.obj (Opposite.unop j)) n p := by
  letI : ∀ (j : Jᵒᵖ) (i : ℤ), HasProduct (X.obj j i) :=
    fun j i => productTotalNatHasProduct (M.obj (Opposite.unop j))
      (hneg (Opposite.unop j)) i
  simpa [productTotalOneBandTermIso, Pi.finiteBandOneCoordinateIso,
    productTotalAdjacentLowerArrow, Pi.finiteBandOneIndex, HomologicalComplex.comp_f,
    Category.assoc] using productTotalTailIntervalQuotientIso_original_coordinate
      (M.obj (Opposite.unop j)) (hneg (Opposite.unop j))
      (mk₁ (productTotalAdjacentLowerArrow p)) n (Pi.finiteBandOneIndex p)

/-- The actual one-column coefficient map retains the original coefficient at that cell. -/
theorem productTotalNativeOneBandCoefficientMap_coordinate
    {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℕ) (n : ℤ) :
    (productTotalNativeOneBandCoefficientMap M hneg f p).f n ≫ (e k p n).hom =
      (e j p n).hom ≫ X.map f n p := by
  letI : ∀ (j : Jᵒᵖ) (i : ℤ), HasProduct (X.obj j i) :=
    fun j i => productTotalNatHasProduct (M.obj (Opposite.unop j))
      (hneg (Opposite.unop j)) i
  let π := cokernel.π ((F j).map (productTotalAdjacentLowerArrow p)) ≫ (q j p).hom
  haveI : Epi π := by dsimp [π]; infer_instance
  haveI : Epi (π.f n) := by
    change Epi ((eval C (.up ℤ) n).map π)
    infer_instance
  have hp := congrArg (fun g => g.f n ≫ (e k p n).hom)
    (productTotalNativeOneBandCoefficientMap_π M hneg f p)
  have hi := congrArg (fun g => g.f n)
    (productTotalNativeTailCoefficientDiagramFunctor_inclusion M hneg f
      ((p : ℤ) : OrderDual ℤ))
  simp only [HomologicalComplex.comp_f, Category.assoc] at hp hi
  apply (cancel_epi (π.f n)).1
  simp only [π, HomologicalComplex.comp_f, Category.assoc]
  rw [hp, productTotalNativeOneBandCoefficient_projection_coordinate]
  rw [reassoc_of% hi, productTotalCoefficient_projection]
  simpa only [π, HomologicalComplex.comp_f, Category.assoc] using
    congrArg (fun g => g ≫ X.map f n p)
      (productTotalNativeOneBandCoefficient_projection_coordinate M hneg j p n).symm

/-- The same original coefficient map preserves the actual native phase-corrected column map. -/
theorem productTotalNativeOneBandCoefficientMap_phase
    {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℕ) :
    productTotalNativeOneBandCoefficientMap M hneg f p ≫ (φ k p).hom =
      (φ j p).hom ≫ (productTotalNativeOriginalColumnCoefficientMap M f p)⟦-(p : ℤ)⟧' := by
  ext n
  simpa [HomologicalComplex.comp_f, productTotalNativeBandColumnShiftIso_hom_f,
    productTotalBandColumnComponentIso, productTotalOneBandTermIso,
    Pi.finiteBandOneCoordinateIso, productUniqueIso_hom, productTotalAdjacentBandIndex,
    productTotalNativeOriginalColumnCoefficientMap, productTotalCoefficientCellFunctor,
    CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorObjXIso, sub_eq_add_neg,
    Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc] using
      congrArg (fun g => ((p : ℤ) * (n - (p : ℤ))).negOnePow • g)
        (productTotalNativeOneBandCoefficientMap_coordinate M hneg f p n)

/-- The actual native first-page coefficient component retains the original one-column
quotient map under the native band readers. -/
theorem productTotalNativeFirstPageColumnBandIso_coefficient
    {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℕ) (q : ℤ) :
    ((((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).map f).hom
        1 (by omega)).f ((p : ℤ), q)) ≫
        (productTotalNativeFirstPageColumnBandIso (M.obj (Opposite.unop k))
          (hneg (Opposite.unop k)) p q).hom =
      (productTotalNativeFirstPageColumnBandIso (M.obj (Opposite.unop j))
          (hneg (Opposite.unop j)) p q).hom ≫
        homologyMap (productTotalNativeOneBandCoefficientMap M hneg f p) ((p : ℤ) + q) := by
  let ψ := (productTotalNativeSpectralObjectCoefficientFunctor M hneg).map f
  have h := Hom.spectralSequenceFirstPageXIso_hom
    (integerStagePageCore productTotalIntegerTailStage) ψ ((p : ℤ), q)
  have h' := congrArg (fun g => g ≫ homologyMap (q k p).hom ((p : ℤ) + q)) h
  simpa [productTotalNativeFirstPageColumnBandIso,
    productTotalNativeIntegerCoefficientSpectralSequenceFunctor,
    productTotalNativeSpectralObjectCoefficientFunctor, productTotalNativeOneBandCoefficientMap,
    productTotalTailIntervalHomologyIso, productTotalAdjacentLowerArrow, integerStagePageCore,
    productTotalIntegerTailStage, ψ, ofMonicComplexDiagramMap_hom_app,
    homologyMap_comp, homologyMap_id, Iso.hom_inv_id_assoc, Category.assoc] using h'

/-- The actual noninvertible coefficient maps preserve the original native phase/shift
first-page homology reader. -/
theorem productTotalNativeFirstPageOriginalRowIso_coefficient
    {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℕ) (q : ℤ) :
    ((((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).map f).hom
        1 (by omega)).f ((p : ℤ), q)) ≫
        (productTotalNativeFirstPageOriginalRowIso (M.obj (Opposite.unop k))
          (hneg (Opposite.unop k)) p q).hom =
      (productTotalNativeFirstPageOriginalRowIso (M.obj (Opposite.unop j))
          (hneg (Opposite.unop j)) p q).hom ≫
        homologyMap (productTotalNativeOriginalColumnCoefficientMap M f p) q := by
  have hφ := congrArg (fun g => (homologyFunctor C (.up ℤ) ((p : ℤ) + q)).map g)
    (productTotalNativeOneBandCoefficientMap_phase M hneg f p)
  simp only [Functor.map_comp] at hφ
  simp only [productTotalNativeFirstPageOriginalRowIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% (productTotalNativeFirstPageColumnBandIso_coefficient M hneg f p q)]
  rw [reassoc_of% hφ]
  exact congrArg
    (fun g => (productTotalNativeFirstPageColumnBandIso (M.obj (Opposite.unop j))
      (hneg (Opposite.unop j)) p q).hom ≫
      homologyMap (φ j p).hom ((p : ℤ) + q) ≫ g)
    (((CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) ((p : ℤ) + q) q
      (by omega)).hom.naturality (productTotalNativeOriginalColumnCoefficientMap M f p)))

end HomologicalComplex₂
