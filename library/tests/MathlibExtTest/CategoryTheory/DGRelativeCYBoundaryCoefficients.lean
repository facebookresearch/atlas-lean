/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGRelativeCYBoundaryCoefficients

/-!
# Tests for the relative boundary coefficients
-/

open CategoryTheory MonoidalCategory CochainComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYBoundaryCoefficients
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels

universe u
variable {k : Type u} [Field k] {n : ℤ} {A B : DGCat k} {S : NegativeTraceSystem k}
  {DA : CYCategoryData S A} {DB : CYCategoryData S B}

-- The chosen primitive bounds the negative transfer in the actual Hom complex.
example {f : A ⟶ B} (F : RelativeCYContext S f DA DB) (a : RelativeNegativeClass S f n) :
    ∃ (b : DGHom k (1 - n) DA.inverse.replacement.module DA.bar.module)
      (h : DGHom k (-n) DB.inverse.replacement.module DB.bar.module),
      dgDifferential k (1 - n) b = 0 ∧
      dgDifferential k (-n) h =
        -degreeCast (dgHomComplex k DB.inverse.replacement.module DB.bar.module) (by omega)
          ((phiTransfer F.induction F.counit F.dualBaseChange F.dualCounit).f (1 - n) b) := by
  obtain ⟨b, h, hb, _, _, hh⟩ := exists_coefficients F a
  exact ⟨b, h, hb, hh⟩

-- A negative projection still gives the prescribed normalization on every scalar.
example {K L : Cochains k} {g : K ⟶ L}
    (shift : CofibrantShiftModel (⟨DA.bar.module, DA.bar.cofibrant⟩) (1 - n))
    (a : (𝟙_ (Cochains k))⟦n⟧ ⟶ mappingCone g) (p : K ⟶ (S.negative A).complex)
    (v : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    DA.evaluation.comparison.f (1 - n) (DA.projection.map.f (1 - n)
      (-(p.f (1 - n) ((mappingCone.fst g).val.v (-n) (1 - n) (by omega) (a.f (-n) v))))) =
      shiftedUnitScalar k n v • (projectedBoundary DA shift a (-p)).graded :=
  (projectedBoundary DA shift a (-p)).normalized v
