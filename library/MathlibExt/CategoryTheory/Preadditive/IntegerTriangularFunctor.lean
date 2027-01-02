/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.IntegerTriangularProduct
public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularProductNaturality
public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularPrefix
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Functor transport of the full integer triangular comparison

An additive functor preserving the two specified full integer products transports
the original indexing comparison, triangular isomorphism and inverse projections.
The positive product preservation is earned from the original limiting fan and
the lower support bound. No new triangular inverse is constructed.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]

section PositiveProduct

variable (r₀ : ℤ) (X : ℤ → C) [HasProduct X]
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))
  (H : C ⥤ D) [H.Additive] [PreservesLimit (Discrete.functor X) H]

local instance : HasProduct (fun i : ℤ => H.obj (X i)) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ X)) (fun i => H.map (Pi.π X i)),
    isLimitOfHasProductOfPreservesLimit H X⟩

include hx

/-- Preserving the full product earns preservation of its positive-row product. -/
theorem positiveFamily_product_preserved :
    PreservesLimit (Discrete.functor (positiveFamily r₀ X)) H := by
  refine preservesLimit_of_preserves_limit_cone (positiveProductFanIsLimit r₀ X hx) ?_
  refine (Fan.isLimitMapConeEquiv H (positiveFamily r₀ X) (positiveProductFan r₀ X)).symm ?_
  change IsLimit
    (Fan.mk (H.obj (∏ᶜ X)) (fun n : ℕ => H.map (Pi.π X (r₀ + (n : ℤ)))))
  have hlim : IsLimit (Fan.mk (∏ᶜ (fun i : ℤ => H.obj (X i)))
      (fun n : ℕ => Pi.π (fun i : ℤ => H.obj (X i)) (r₀ + (n : ℤ)))) :=
    positiveProductFanIsLimit r₀ (fun i : ℤ => H.obj (X i))
      (fun i hi => H.map_isZero (hx i hi))
  refine hlim.ofIsoLimit (Fan.ext (PreservesProduct.iso H X).symm ?_)
  intro n
  change Pi.π (fun i : ℤ => H.obj (X i)) (r₀ + (n : ℤ)) =
    (PreservesProduct.iso H X).inv ≫ H.map (Pi.π X (r₀ + (n : ℤ)))
  rw [← piComparison_comp_π H X (r₀ + (n : ℤ)),
    ← PreservesProduct.iso_hom, Iso.inv_hom_id_assoc]

/-- The actual full-to-positive indexing isomorphism commutes with the two product charts. -/
theorem indexNatIso_map_product :
    letI : HasProduct (positiveFamily r₀ X) := positiveFamilyHasProduct r₀ X hx
    letI : HasProduct (fun n => H.obj (positiveFamily r₀ X n)) :=
      positiveFamilyHasProduct r₀ (fun i : ℤ => H.obj (X i)) (fun i hi => H.map_isZero (hx i hi))
    letI : PreservesLimit (Discrete.functor (positiveFamily r₀ X)) H :=
      positiveFamily_product_preserved r₀ X hx H
    H.mapIso (indexNatIso r₀ X hx) ≪≫ PreservesProduct.iso H (positiveFamily r₀ X) =
      PreservesProduct.iso H X ≪≫ indexNatIso r₀ (fun i : ℤ => H.obj (X i)) (fun i hi =>
        H.map_isZero (hx i hi)) := by
  letI : HasProduct (positiveFamily r₀ (fun i : ℤ => H.obj (X i))) :=
    positiveFamilyHasProduct r₀ (fun i : ℤ => H.obj (X i)) (fun i hi => H.map_isZero (hx i hi))
  apply Iso.ext
  apply Pi.hom_ext
  intro n
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    PreservesProduct.iso_hom, piComparison_comp_π, ← H.map_comp,
    indexNatIso_hom_π]

/-- The inverse indexing chart retains the original full integer projections. -/
theorem indexNatIso_inv_map_product :
    letI : HasProduct (positiveFamily r₀ X) := positiveFamilyHasProduct r₀ X hx
    letI : HasProduct (fun n => H.obj (positiveFamily r₀ X n)) :=
      positiveFamilyHasProduct r₀ (fun i : ℤ => H.obj (X i)) (fun i hi => H.map_isZero (hx i hi))
    letI : PreservesLimit (Discrete.functor (positiveFamily r₀ X)) H :=
      positiveFamily_product_preserved r₀ X hx H
    (PreservesProduct.iso H (positiveFamily r₀ X)).inv ≫
        H.map (indexNatIso r₀ X hx).inv =
      (indexNatIso r₀ (fun i : ℤ => H.obj (X i)) (fun i hi => H.map_isZero (hx i hi))).inv ≫
        (PreservesProduct.iso H X).inv := by
  simpa only [Iso.trans_inv, Functor.mapIso_inv] using
    congrArg (fun e => e.inv) (indexNatIso_map_product r₀ X hx H)

end PositiveProduct

section IntegerTriangular

variable (r₀ : ℤ) (X Y : ℤ → C) [HasProduct X] [HasProduct Y]
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))
  (hy : ∀ i : ℤ, i < r₀ → IsZero (Y i))
  (d : ∀ n : ℕ, X (r₀ + (n : ℤ)) ≅ Y (r₀ + (n : ℤ)))
  (a : ∀ n, (k : Fin n) → X (r₀ + (k.val : ℤ)) ⟶ Y (r₀ + (n : ℤ)))
  (H : C ⥤ D) [H.Additive]
  [PreservesLimit (Discrete.functor X) H] [PreservesLimit (Discrete.functor Y) H]

local instance : HasProduct (fun i : ℤ => H.obj (X i)) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ X)) (fun i => H.map (Pi.π X i)),
    isLimitOfHasProductOfPreservesLimit H X⟩
local instance : HasProduct (fun i : ℤ => H.obj (Y i)) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ Y)) (fun i => H.map (Pi.π Y i)),
    isLimitOfHasProductOfPreservesLimit H Y⟩

/-- The original triangular map transports through the full integer product comparisons. -/
theorem integerLowerTriangularIso_hom_map_product :
    H.map (integerLowerTriangularIso r₀ X Y hx hy d a).hom ≫ (PreservesProduct.iso H Y).hom =
      (PreservesProduct.iso H X).hom ≫ (integerLowerTriangularIso r₀ (fun i : ℤ =>
        H.obj (X i)) (fun i : ℤ => H.obj (Y i)) (fun i hi => H.map_isZero (hx i hi)) (fun i hi =>
        H.map_isZero (hy i hi)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))).hom := by
  apply Pi.hom_ext
  intro i
  by_cases hi : r₀ ≤ i
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = r₀ + (n : ℤ) :=
      ⟨positiveIndex r₀ i, (positiveIndex_eq r₀ i hi).symm⟩
    calc
      (H.map (integerLowerTriangularIso r₀ X Y hx hy d a).hom ≫ (PreservesProduct.iso H Y).hom) ≫
        Pi.π (fun i : ℤ => H.obj (Y i)) (r₀ + (n : ℤ)) =
          H.map ((integerLowerTriangularIso r₀ X Y hx hy d a).hom ≫ Pi.π Y (r₀ + (n : ℤ))) := by
            rw [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π,
              ← H.map_comp]
      _ = H.map (Pi.π X (r₀ + (n : ℤ)) ≫ (d n).hom +
          ∑ k : Fin n, Pi.π X (r₀ + (k.val : ℤ)) ≫ a n k) :=
        congrArg H.map (integerLowerTriangularIso_hom_π r₀ X Y hx hy d a n)
      _ = ((PreservesProduct.iso H X).hom ≫ (integerLowerTriangularIso r₀ (fun i : ℤ =>
        H.obj (X i)) (fun i : ℤ => H.obj (Y i)) (fun i hi => H.map_isZero (hx i hi)) (fun i hi =>
        H.map_isZero (hy i hi)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))).hom) ≫
          Pi.π (fun i : ℤ => H.obj (Y i)) (r₀ + (n : ℤ)) := by
            rw [Category.assoc, integerLowerTriangularIso_hom_π]
            simp only [H.map_add, H.map_sum, H.map_comp, Preadditive.comp_add,
              Preadditive.comp_sum, PreservesProduct.iso_hom,
              piComparison_comp_π_assoc, Functor.mapIso_hom]
  · exact (H.map_isZero (hy i (by omega))).eq_of_tgt _ _

/-- The same earned integer isomorphism transports; no new inverse or comparison is assumed. -/
theorem integerLowerTriangularIso_map_product :
    H.mapIso (integerLowerTriangularIso r₀ X Y hx hy d a) ≪≫ PreservesProduct.iso H Y =
      PreservesProduct.iso H X ≪≫ (integerLowerTriangularIso r₀ (fun i : ℤ =>
        H.obj (X i)) (fun i : ℤ => H.obj (Y i)) (fun i hi => H.map_isZero (hx i hi)) (fun i hi =>
        H.map_isZero (hy i hi)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))) := by
  apply Iso.ext
  exact integerLowerTriangularIso_hom_map_product r₀ X Y hx hy d a H

/-- The inverse full-product square is obtained from the actual transported isomorphism. -/
theorem integerLowerTriangularIso_inv_map_product :
    (PreservesProduct.iso H Y).inv ≫ H.map (integerLowerTriangularIso r₀ X Y hx hy d a).inv =
      (integerLowerTriangularIso r₀ (fun i : ℤ => H.obj (X i)) (fun i : ℤ =>
        H.obj (Y i)) (fun i hi => H.map_isZero (hx i hi)) (fun i hi =>
        H.map_isZero (hy i hi)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))).inv ≫
        (PreservesProduct.iso H X).inv := by
  simpa only [Iso.trans_inv, Functor.mapIso_inv] using
    congrArg (fun e => e.inv) (integerLowerTriangularIso_map_product r₀ X Y hx hy d a H)

/-- Every original inverse row, including rows below r0, has the actual mapped projection. -/
@[reassoc]
theorem integerLowerTriangularIso_inv_row_map_product (i : ℤ) :
    (PreservesProduct.iso H Y).inv ≫ H.map ((integerLowerTriangularIso r₀ X Y hx hy d a).inv ≫
      Pi.π X i) =
      (integerLowerTriangularIso r₀ (fun i : ℤ => H.obj (X i)) (fun i : ℤ =>
        H.obj (Y i)) (fun i hi => H.map_isZero (hx i hi)) (fun i hi =>
        H.map_isZero (hy i hi)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))).inv ≫
        Pi.π (fun i : ℤ => H.obj (X i)) i := by
  calc
    _ = ((PreservesProduct.iso H Y).inv ≫ H.map (integerLowerTriangularIso r₀ X Y hx hy d a).inv) ≫
      H.map (Pi.π X i) := by
      rw [H.map_comp, Category.assoc]
    _ = ((integerLowerTriangularIso r₀ (fun i : ℤ => H.obj (X i)) (fun i : ℤ =>
      H.obj (Y i)) (fun i hi => H.map_isZero (hx i hi)) (fun i hi =>
      H.map_isZero (hy i hi)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))).inv ≫
      (PreservesProduct.iso H X).inv) ≫ H.map (Pi.π X i) := by
      rw [integerLowerTriangularIso_inv_map_product r₀ X Y hx hy d a H]
    _ = _ := by
      rw [Category.assoc, ← piComparison_comp_π H X i,
        ← PreservesProduct.iso_hom, Iso.inv_hom_id_assoc]

/-- Zero original rows r0+n remain zero after the transported full integer map. -/
theorem integerLowerTriangularIso_hom_zero_prefix_map_product {Z : C}
    (f : Z ⟶ ∏ᶜ X) (N : ℕ)
    (hf : ∀ n, n < N → f ≫ Pi.π X (r₀ + (n : ℤ)) = 0) :
    ∀ n, n < N → ((H.map f ≫ (PreservesProduct.iso H X).hom) ≫
      (integerLowerTriangularIso r₀ (fun i : ℤ => H.obj (X i)) (fun i : ℤ =>
      H.obj (Y i)) (fun i hi => H.map_isZero (hx i hi)) (fun i hi =>
      H.map_isZero (hy i hi)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))).hom) ≫
      Pi.π (fun i : ℤ => H.obj (Y i)) (r₀ + (n : ℤ)) = 0 := by
  letI : HasProduct (positiveFamily r₀ (fun i : ℤ => H.obj (X i))) :=
    positiveFamilyHasProduct r₀ (fun i : ℤ => H.obj (X i)) (fun i hi => H.map_isZero (hx i hi))
  letI : HasProduct (positiveFamily r₀ (fun i : ℤ => H.obj (Y i))) :=
    positiveFamilyHasProduct r₀ (fun i : ℤ => H.obj (Y i)) (fun i hi => H.map_isZero (hy i hi))
  have hr : ∀ n, n < N →
      ((H.map f ≫ (PreservesProduct.iso H X).hom) ≫ (indexNatIso r₀ (fun i : ℤ =>
        H.obj (X i)) (fun i hi => H.map_isZero (hx i hi))).hom) ≫
        Pi.π (positiveFamily r₀ (fun i : ℤ => H.obj (X i))) n = 0 := by
    intro n hn
    simp only [Category.assoc, indexNatIso_hom_π, PreservesProduct.iso_hom,
      piComparison_comp_π, ← H.map_comp, hf n hn, H.map_zero]
  intro n hn
  simpa only [integerLowerTriangularIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, indexNatIso_inv_π] using
      lowerTriangularIso_hom_zero_prefix (positiveFamily r₀ (fun i : ℤ =>
        H.obj (X i))) (positiveFamily r₀ (fun i : ℤ => H.obj (Y i)))
        (fun n => H.mapIso (d n)) (fun n k => H.map (a n k)) ((H.map f ≫
          (PreservesProduct.iso H X).hom) ≫
          (indexNatIso r₀ (fun i : ℤ => H.obj (X i)) (fun i hi =>
            H.map_isZero (hx i hi))).hom) N hr n hn

/-- The same original positive-row support is retained by the transported actual inverse. -/
theorem integerLowerTriangularIso_inv_zero_prefix_map_product {Z : C}
    (f : Z ⟶ ∏ᶜ Y) (N : ℕ)
    (hf : ∀ n, n < N → f ≫ Pi.π Y (r₀ + (n : ℤ)) = 0) :
    ∀ n, n < N → ((H.map f ≫ (PreservesProduct.iso H Y).hom) ≫
      (integerLowerTriangularIso r₀ (fun i : ℤ => H.obj (X i)) (fun i : ℤ =>
      H.obj (Y i)) (fun i hi => H.map_isZero (hx i hi)) (fun i hi =>
      H.map_isZero (hy i hi)) (fun n => H.mapIso (d n)) (fun n k => H.map (a n k))).inv) ≫
      Pi.π (fun i : ℤ => H.obj (X i)) (r₀ + (n : ℤ)) = 0 := by
  letI : HasProduct (positiveFamily r₀ (fun i : ℤ => H.obj (X i))) :=
    positiveFamilyHasProduct r₀ (fun i : ℤ => H.obj (X i)) (fun i hi => H.map_isZero (hx i hi))
  letI : HasProduct (positiveFamily r₀ (fun i : ℤ => H.obj (Y i))) :=
    positiveFamilyHasProduct r₀ (fun i : ℤ => H.obj (Y i)) (fun i hi => H.map_isZero (hy i hi))
  have hr : ∀ n, n < N →
      ((H.map f ≫ (PreservesProduct.iso H Y).hom) ≫ (indexNatIso r₀ (fun i : ℤ =>
        H.obj (Y i)) (fun i hi => H.map_isZero (hy i hi))).hom) ≫
        Pi.π (positiveFamily r₀ (fun i : ℤ => H.obj (Y i))) n = 0 := by
    intro n hn
    simp only [Category.assoc, indexNatIso_hom_π, PreservesProduct.iso_hom,
      piComparison_comp_π, ← H.map_comp, hf n hn, H.map_zero]
  intro n hn
  simpa only [integerLowerTriangularIso, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, indexNatIso_inv_π] using
      lowerTriangularIso_inv_zero_prefix (positiveFamily r₀ (fun i : ℤ =>
        H.obj (X i))) (positiveFamily r₀ (fun i : ℤ => H.obj (Y i)))
        (fun n => H.mapIso (d n)) (fun n k => H.map (a n k)) ((H.map f ≫
          (PreservesProduct.iso H Y).hom) ≫
          (indexNatIso r₀ (fun i : ℤ => H.obj (Y i)) (fun i hi =>
            H.map_isZero (hy i hi))).hom) N hr n hn

end IntegerTriangular

end CategoryTheory.Limits.Pi
