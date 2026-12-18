/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeIntegerPages
public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimitNaturality
public import MathlibExt.Algebra.Homology.CountableProductPrefixDepthNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.NativeSpectralSequenceMap
import Mathlib.Tactic

/-! # Actual coefficient diagrams of the original native product-tail sequence -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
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
local notation "χ" j i => productTotalNatTermIso (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j)) i
local notation "b" j => productTotalNatDiagonal (M.obj (Opposite.unop j))
local notation "a" j => productTotalNatEarlier (M.obj (Opposite.unop j))
local notation "hr" => fun j => productTotalNatDifferential_rows
  (M.obj (Opposite.unop j)) (hneg (Opposite.unop j))
local notation "hc" => productTotalCoefficient_coordinates M hneg
local notation "TF" n => countableProductTailCoefficientFunctor K X χ b a hr hc n
local notation "F" j => productTotalNativeTailFunctor (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j))
local notation "O" j => productTotalNativeSpectralObject (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j))
local notation "S" j => productTotalNativeIntegerSpectralSequence (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j))

/-- The original coefficient arrows form a functor into the original tail diagrams.
Its depth square is the existing tail-family square. -/
def productTotalNativeTailCoefficientDiagramFunctor :
    Jᵒᵖ ⥤ (OrderDual ℤ ⥤ CochainComplex C ℤ) := by
  letI : ∀ (j : Jᵒᵖ) (i : ℤ), HasProduct (X.obj j i) :=
    fun j i => productTotalNatHasProduct (M.obj (Opposite.unop j))
      (hneg (Opposite.unop j)) i
  exact
    { obj := fun j => F j
      map := fun {j k} f =>
        { app := fun z => (TF (z : ℤ).toNat).map f
          naturality := by
            intro z z' g
            have hz : (z' : ℤ).toNat ≤ (z : ℤ).toNat :=
              Int.toNat_mono (show (z' : ℤ) ≤ (z : ℤ) from leOfHom g)
            simpa only [productTotalNativeTailFunctor, countableProductTailFunctor] using
              (countableProductTail_depth_family K X χ b a hr hc
                (z' : ℤ).toNat (z : ℤ).toNat hz f).symm }
      map_id := by
        intro j
        ext z
        change (TF (z : ℤ).toNat).map (𝟙 j) = 𝟙 _
        exact Functor.map_id _ _
      map_comp := by
        intro j k l f g
        ext z
        change (TF (z : ℤ).toNat).map (f ≫ g) =
          (TF (z : ℤ).toNat).map f ≫ (TF (z : ℤ).toNat).map g
        exact Functor.map_comp _ _ _ }

/-- Every original tail coefficient component retains the original ambient total map. -/
theorem productTotalNativeTailCoefficientDiagramFunctor_inclusion
    {j k : Jᵒᵖ} (f : j ⟶ k) (z : OrderDual ℤ) :
    letI : ∀ (j : Jᵒᵖ) (i : ℤ), HasProduct (X.obj j i) :=
      fun j i => productTotalNatHasProduct (M.obj (Opposite.unop j))
        (hneg (Opposite.unop j)) i
    ((productTotalNativeTailCoefficientDiagramFunctor M hneg).map f).app z ≫
        kernel.ι (countableProductPrefixProjection (K.obj k) (X.obj k)
          (χ k) (b k) (a k) (hr k) (z : ℤ).toNat) =
      kernel.ι (countableProductPrefixProjection (K.obj j) (X.obj j)
        (χ j) (b j) (a j) (hr j) (z : ℤ).toNat) ≫ K.map f := by
  letI : ∀ (j : Jᵒᵖ) (i : ℤ), HasProduct (X.obj j i) :=
    fun j i => productTotalNatHasProduct (M.obj (Opposite.unop j))
      (hneg (Opposite.unop j)) i
  exact countableProductTailCoefficientFunctor_map_ι K X χ b a hr hc (z : ℤ).toNat f

/-- The actual original coefficient arrows form their native spectral-object diagram. -/
def productTotalNativeSpectralObjectCoefficientFunctor :
    Jᵒᵖ ⥤ SpectralObject C (OrderDual ℤ) where
  obj j := O j
  map {j k} f := ofMonicComplexDiagramMap
    (fun g => productTotalNativeTailFunctor_map_mono (M.obj (Opposite.unop j))
      (hneg (Opposite.unop j)) g)
    (fun g => productTotalNativeTailFunctor_map_mono (M.obj (Opposite.unop k))
      (hneg (Opposite.unop k)) g)
    ((productTotalNativeTailCoefficientDiagramFunctor M hneg).map f)
  map_id j := by
    rw [Functor.map_id, ofMonicComplexDiagramMap_id]
  map_comp f g := by
    rw [Functor.map_comp, ofMonicComplexDiagramMap_comp]

/-- The actual native coefficient spectral-object maps give the same full integer-page
sequence diagram, with the existing native identity and composition laws. -/
def productTotalNativeIntegerCoefficientSpectralSequenceFunctor :
    Jᵒᵖ ⥤ SpectralSequence C
      (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 where
  obj j := S j
  map f :=
    ((productTotalNativeSpectralObjectCoefficientFunctor M hneg).map f).nativeSpectralSequenceMap
      (integerStagePageCore productTotalIntegerTailStage)
  map_id j := by
    rw [Functor.map_id, Hom.nativeSpectralSequenceMap_id]
  map_comp f g := by
    rw [Functor.map_comp, Hom.nativeSpectralSequenceMap_comp]

/-- The actual coefficient map commutes with the original successor-page reader. -/
theorem productTotalNativeIntegerCoefficientSpectralSequenceFunctor_successor
    {j k : Jᵒᵖ} (f : j ⟶ k) (r r' : ℤ) (pq : ℤ × ℤ)
    (hrr' : r + 1 = r') (hr : 1 ≤ r) :
    homologyMap
        (((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).map f).hom r hr)
        pq ≫ ((S k).iso r r' pq hrr' hr).hom =
      ((S j).iso r r' pq hrr' hr).hom ≫
        (((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).map f).hom
          r' (by omega)).f pq :=
  ((productTotalNativeIntegerCoefficientSpectralSequenceFunctor M hneg).map f).comm
    r r' pq hrr' hr

end HomologicalComplex₂
