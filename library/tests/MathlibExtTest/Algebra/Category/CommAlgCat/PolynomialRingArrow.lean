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

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialRingArrow
public import Mathlib.Data.ZMod.Basic

/-!
# Actual ground-changing polynomial ring-arrow resolution client

The original square has ground ℤ→ℤ/4 and target polynomial rings on Unit.
The canonical ring-arrow comonad produces its actual augmented resolution
map. The original degree-zero variable indexed by C_7 maps to the variable
indexed by C_3; the nonzero coefficient C_4 is killed. All original
simplicial operators commute with the actual map by native functoriality.

An explicit adapter also takes source and target polynomial carriers in
universes 1 and 2 to the stable arrow world, retaining both original ground
and target maps. No desired resolution map is input.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace CommAlgCat.PolynomialRingArrowTest

open PolynomialRingArrow

abbrev S := ZMod 4
abbrev P := MvPolynomial Unit ℤ
abbrev Q := MvPolynomial Unit S

abbrev source : Arrow CommRingCat.{0} :=
  Arrow.mk (CommRingCat.ofHom (MvPolynomial.C : ℤ →+* P))

abbrev target : Arrow CommRingCat.{0} :=
  Arrow.mk (CommRingCat.ofHom (MvPolynomial.C : S →+* Q))

def coefficientChange : P →+* Q := polynomialMap (Int.castRingHom S) (id : Unit → Unit)

def actualSquare : source ⟶ target :=
  Arrow.homMk (CommRingCat.ofHom (Int.castRingHom S))
    (CommRingCat.ofHom coefficientChange) (by
      apply CommRingCat.hom_ext
      change (MvPolynomial.C : S →+* Q).comp (Int.castRingHom S) =
        coefficientChange.comp (MvPolynomial.C : ℤ →+* P)
      apply RingHom.ext
      intro r
      exact (polynomialMap_C (Int.castRingHom S) (id : Unit → Unit) r).symm)

/-- The actual canonical simplicial map comes from the original ring square. -/
def actualResolutionMap := ringResolutionFunctor.map actualSquare

theorem actualVariableSeven_image :
    (actualResolutionMap.left.app (op ⦋0⦌)).hom
      (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : P)) =
        MvPolynomial.X (MvPolynomial.C (3 : S) : Q) := by
  rw [actualResolutionMap, ringResolutionMap_zero_X]
  change MvPolynomial.X (coefficientChange (MvPolynomial.C (7 : ℤ))) = _
  rw [coefficientChange, polynomialMap_C]
  rfl

theorem actualCoefficientFour_image :
    (actualResolutionMap.left.app (op ⦋0⦌)).hom
      (MvPolynomial.C (4 : ℤ) : MvPolynomial P ℤ) = 0 := by
  change polynomialMap (Int.castRingHom S) (fun a : P => coefficientChange a)
    (MvPolynomial.C (4 : ℤ)) = 0
  rw [polynomialMap_C]
  change MvPolynomial.C (0 : S) = 0
  exact map_zero _

theorem actualCoefficientFour_ne_zero :
    (MvPolynomial.C (4 : ℤ) : MvPolynomial P ℤ) ≠ 0 := by
  intro h
  have h' := congrArg (MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ : P => (0 : ℤ))) h
  rw [MvPolynomial.eval₂Hom_C, map_zero] at h'
  exact (by decide : (4 : ℤ) ≠ 0) h'

theorem actualAllOperators_commute {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) :
    (ringResolutionFunctor.obj source).left.map θ ≫ actualResolutionMap.left.app j =
      actualResolutionMap.left.app i ≫ (ringResolutionFunctor.obj target).left.map θ :=
  ringResolutionMap_naturality actualSquare θ

def sourceHighMap : ℤ →+* ULift.{1} P :=
  (ULift.ringEquiv (R := P)).symm.toRingHom.comp (MvPolynomial.C : ℤ →+* P)

def targetHighMap : S →+* ULift.{2} Q :=
  (ULift.ringEquiv (R := Q)).symm.toRingHom.comp (MvPolynomial.C : S →+* Q)

def carrierHighMap : ULift.{1} P →+* ULift.{2} Q :=
  (ULift.ringEquiv (R := Q)).symm.toRingHom.comp
    (coefficientChange.comp (ULift.ringEquiv (R := P)).toRingHom)

theorem highGroundSquare :
    targetHighMap.comp (Int.castRingHom S) = carrierHighMap.comp sourceHighMap := by
  apply RingHom.ext
  intro r
  exact congrArg (ULift.up : Q → ULift.{2} Q)
    (polynomialMap_C (Int.castRingHom S) (id : Unit → Unit) r).symm

/-- Actual original carrier heights 1 and 2 are retained by the explicit stable-world adapter. -/
def independentHeightSquare :=
  liftedSquare sourceHighMap targetHighMap (Int.castRingHom S) carrierHighMap highGroundSquare

def independentHeightResolutionMap := ringResolutionFunctor.map independentHeightSquare

theorem independentHeightAllOperators_commute {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) :
    (ringResolutionFunctor.obj _).left.map θ ≫ independentHeightResolutionMap.left.app j =
      independentHeightResolutionMap.left.app i ≫ (ringResolutionFunctor.obj _).left.map θ :=
  ringResolutionMap_naturality independentHeightSquare θ

end CommAlgCat.PolynomialRingArrowTest

end
