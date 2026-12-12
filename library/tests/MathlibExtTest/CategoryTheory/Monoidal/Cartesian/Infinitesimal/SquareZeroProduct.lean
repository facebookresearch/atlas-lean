/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProduct
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DualNumber

/-!
Two independent square-zero coordinates in the iterated dual numbers have nonzero product.
The canonical disk multiplication retains that product, also in a Bool-parameter family.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (fst snd toUnit)
open scoped CommRingObj RingObj DualNumber

namespace SquareZeroProductTest

section Abstract

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C] (R : C)

local notation "D" => firstOrderInfinitesimals R

section Ring

variable [RingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

example : productAxis R false ≫ fst D D = 𝟙 D := by simp [productAxis]
example : productAxis R false ≫ snd D D = toUnit D ≫ zero R := by simp [productAxis]
example : productAxis R true ≫ fst D D = toUnit D ≫ zero R := by simp [productAxis]
example : productAxis R true ≫ snd D D = 𝟙 D := by simp [productAxis]

example (b : Bool) : zero R ≫ productAxis R b = productOrigin R := zero_productAxis R b

end Ring

variable [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

example (b : Bool) : productAxis R b ≫ multiply R = toUnit D ≫ zero R :=
  productAxis_multiply R b

end Abstract

section Types

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Inner := DualNumber (ZMod 2)
private abbrev R := DualNumber Inner
private abbrev D := firstOrderInfinitesimals R

private def innerEpsilon : Inner := TrivSqZeroExt.inr 1
private def epsilon : R := TrivSqZeroExt.inl innerEpsilon
private def eta : R := TrivSqZeroExt.inr 1

private theorem epsilon_sq : epsilon * epsilon = 0 := by
  have hinner : innerEpsilon * innerEpsilon = 0 := TrivSqZeroExt.inr_mul_inr (ZMod 2) _ _
  calc
    epsilon * epsilon = (TrivSqZeroExt.inl (innerEpsilon * innerEpsilon) : R) :=
      TrivSqZeroExt.inl_mul_inl Inner innerEpsilon innerEpsilon
    _ = 0 := by rw [hinner, TrivSqZeroExt.inl_zero]

private theorem eta_sq : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem product_ne_zero : epsilon * eta ≠ 0 := by
  rw [epsilon, eta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  intro h
  have h' := congrArg (fun value : R ↦ TrivSqZeroExt.snd (TrivSqZeroExt.snd value)) h
  simp [innerEpsilon] at h'

private def diskPoint (x : R) (hx : x * x = 0) : 𝟙_ Type ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ (fun _ ↦ hx))

private theorem diskPoint_coord (x : R) (hx : x * x = 0) : ι R (diskPoint x hx PUnit.unit) = x :=
  congrArg (fun f : 𝟙_ Type ⟶ R ↦ f PUnit.unit) (firstOrderInfinitesimals.lift_ι _ _)

private def diskPair : D ⊗ D :=
  (diskPoint epsilon epsilon_sq PUnit.unit, diskPoint eta eta_sq PUnit.unit)

private theorem product_coord : ι R (multiply R diskPair) = epsilon * eta := by
  have h := congrArg (fun f : D ⊗ D ⟶ R ↦ f diskPair) (multiply_ι R)
  change ι R (multiply R diskPair) = ι R diskPair.1 * ι R diskPair.2 at h
  exact h.trans
    (congrArg₂ (· * ·) (diskPoint_coord epsilon epsilon_sq) (diskPoint_coord eta eta_sq))

example : ι R (multiply R diskPair) ≠ 0 := by
  rw [product_coord]
  exact product_ne_zero

private def parameterReadout : D ⊗ (Bool : Type) ⟶ R :=
  ↾fun pair ↦ if pair.2 then ι R pair.1 else 0

private def productReadout : (D ⊗ D) ⊗ (Bool : Type) ⟶ R :=
  multiply R ▷ (Bool : Type) ≫ parameterReadout

example : productReadout (diskPair, true) = epsilon * eta := product_coord
example : productReadout (diskPair, false) = 0 := rfl

end Types

end SquareZeroProductTest
