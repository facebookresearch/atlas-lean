/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.IdempotentSupport
public import MathlibExt.Algebra.Module.IntegerPrimary.Annihilators
public import MathlibExt.Algebra.Module.IntegerPrimary.PowerLayers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Original zero-divisor ring coefficients on native integer primary support

The module is the coefficient ring `ZMod 12` over itself. Its two-primary support
is the original four-scalar kernel and its three-primary support is the original
nine-scalar kernel, derived from the actual idempotent scalar laws. Nonzero ring
coefficients three and four kill opposite primary supports and remain nonzero
on the other support. Their original composition is zero. The finite support
criterion detects the whole original map and rejects detection by one component.
-/

@[expose] public noncomputable section

open Submodule

namespace MathlibExtTest.IntegerPrimaryZeroDivisorRing

/-- The actual coefficient ring has zero divisors. -/
abbrev R := ZMod 12

/-- The original two-primary unit is the nonzero ring element three. -/
def twoUnit : integerPrimaryOverRing R R 2 :=
  ⟨3, (integerPrimaryOverRing_mem_iff R R 2 3).2 ⟨2, by norm_num [smul_eq_mul]⟩⟩

/-- The original three-primary unit is the nonzero ring element four. -/
def threeUnit : integerPrimaryOverRing R R 3 :=
  ⟨4, (integerPrimaryOverRing_mem_iff R R 3 4).2 ⟨1, by norm_num [smul_eq_mul]⟩⟩

/-- Both original native primary units are nonzero. -/
lemma primaryUnits_nonzero : twoUnit ≠ 0 ∧ threeUnit ≠ 0 := by
  constructor
  · intro h
    have H := congrArg Subtype.val h
    norm_num [twoUnit] at H
  · intro h
    have H := congrArg Subtype.val h
    norm_num [threeUnit] at H

/-- The original four-scalar operator is idempotent on the actual coefficient ring. -/
lemma fourScalar_idempotent :
    ((4 : ℤ) • (LinearMap.id : R →ₗ[R] R)).comp (4 • LinearMap.id) = 4 • LinearMap.id := by
  ext x
  change (4 : ℤ) • ((4 : ℤ) • x) = (4 : ℤ) • x
  norm_num [smul_smul, smul_eq_mul]

/-- The original nine-scalar operator is idempotent on the actual coefficient ring. -/
lemma nineScalar_idempotent :
    ((9 : ℤ) • (LinearMap.id : R →ₗ[R] R)).comp (9 • LinearMap.id) = 9 • LinearMap.id := by
  ext x
  change (9 : ℤ) • ((9 : ℤ) • x) = (9 : ℤ) • x
  norm_num [smul_smul, smul_eq_mul]

/-- Actual idempotence gives the original finite two-primary kernel. -/
lemma primaryTwo_eq_kernelFour :
    integerPrimaryOverRing R R 2 = ((4 : ℤ) • (LinearMap.id : R →ₗ[R] R)).ker :=
  integerPrimaryOverRing_eq_power_kernel R R 2 2 (by decide) fourScalar_idempotent

/-- Actual idempotence gives the original finite three-primary kernel. -/
lemma primaryThree_eq_kernelNine :
    integerPrimaryOverRing R R 3 = ((9 : ℤ) • (LinearMap.id : R →ₗ[R] R)).ker :=
  integerPrimaryOverRing_eq_power_kernel R R 3 2 (by decide) nineScalar_idempotent

/-- The original coefficient-three map is linear over the actual coefficient ring. -/
def coefficientThree : R →ₗ[R] R where
  toFun x := x * 3
  map_add' x y := add_mul x y 3
  map_smul' a x := mul_assoc a x 3

/-- The original coefficient-four map is linear over the actual coefficient ring. -/
def coefficientFour : R →ₗ[R] R where
  toFun x := x * 4
  map_add' x y := add_mul x y 4
  map_smul' a x := mul_assoc a x 4

/-- Both original coefficient maps are nonzero. -/
lemma coefficients_nonzero : coefficientThree ≠ 0 ∧ coefficientFour ≠ 0 := by
  constructor
  · intro h
    have H := LinearMap.congr_fun h (1 : R)
    norm_num [coefficientThree] at H
  · intro h
    have H := LinearMap.congr_fun h (1 : R)
    norm_num [coefficientFour] at H

/-- The two nonzero original coefficients have zero original composition. -/
lemma coefficients_comp_zero : coefficientFour.comp coefficientThree = 0 := by
  ext x
  change (x * 3) * 4 = 0
  rw [mul_assoc, show (3 : R) * 4 = 0 by norm_num, mul_zero]

/-- The coefficient-three restriction vanishes on the entire native three-primary support. -/
lemma coefficientThree_primaryThree_zero : integerPrimaryOverRingMap R 3 coefficientThree = 0 := by
  rw [integerPrimaryOverRingMap_eq_zero_iff]
  intro x hx
  rw [primaryThree_eq_kernelNine] at hx
  change (9 : ℤ) • x = 0 at hx
  have h9 : x * (9 : R) = 0 := by simpa [smul_eq_mul, mul_comm] using hx
  change x * 3 = 0
  calc
    x * 3 = x * ((9 : R) * 3) := by norm_num
    _ = (x * 9) * 3 := (mul_assoc _ _ _).symm
    _ = 0 := by rw [h9, zero_mul]

/-- The coefficient-four restriction vanishes on the entire native two-primary support. -/
lemma coefficientFour_primaryTwo_zero : integerPrimaryOverRingMap R 2 coefficientFour = 0 := by
  rw [integerPrimaryOverRingMap_eq_zero_iff]
  intro x hx
  rw [primaryTwo_eq_kernelFour] at hx
  change (4 : ℤ) • x = 0 at hx
  simpa [coefficientFour, smul_eq_mul, mul_comm] using hx

/-- Coefficient three retains the original nonzero two-primary value nine. -/
lemma coefficientThree_twoUnit :
    (integerPrimaryOverRingMap R 2 coefficientThree twoUnit : R) = 9 := by
  norm_num [integerPrimaryOverRingMap_apply, coefficientThree, twoUnit]

/-- Coefficient four retains the original nonzero three-primary value four. -/
lemma coefficientFour_threeUnit :
    (integerPrimaryOverRingMap R 3 coefficientFour threeUnit : R) = 4 := by
  norm_num [integerPrimaryOverRingMap_apply, coefficientFour, threeUnit]

/-- Each coefficient kills one full native support while retaining a nonzero value on the other. -/
lemma opposite_support_loss_and_survival :
    integerPrimaryOverRingMap R 3 coefficientThree = 0 ∧
      integerPrimaryOverRingMap R 2 coefficientFour = 0 ∧
      integerPrimaryOverRingMap R 2 coefficientThree ≠ 0 ∧
      integerPrimaryOverRingMap R 3 coefficientFour ≠ 0 := by
  refine ⟨coefficientThree_primaryThree_zero, coefficientFour_primaryTwo_zero, ?_, ?_⟩
  · intro h
    have H := congrArg Subtype.val (LinearMap.congr_fun h twoUnit)
    rw [coefficientThree_twoUnit] at H
    norm_num at H
  · intro h
    have H := congrArg Subtype.val (LinearMap.congr_fun h threeUnit)
    rw [coefficientFour_threeUnit] at H
    norm_num at H

/-- The actual finite original scalar supports used for exhaustive detection. -/
def supportScalars : Fin 2 → ℤ := ![4, 3]

/-- Explicit original Bezout coefficients establish pairwise support coprimality. -/
lemma supportScalars_coprime :
    ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise
      (fun i j => IsCoprime (supportScalars i) (supportScalars j)) := by
  intro i hi j hj hij
  fin_cases i <;> fin_cases j
  all_goals simp [supportScalars] at hij ⊢
  all_goals first | exact ⟨1, -1, by norm_num⟩ | exact ⟨-1, 1, by norm_num⟩

/-- The original twelve-product scalar annihilates the whole actual coefficient ring. -/
lemma supportProduct_annihilates (x : R) : (∏ i : Fin 2, supportScalars i) • x = 0 := by
  norm_num [supportScalars, Fin.prod_univ_succ, smul_eq_mul]

/-- The original two and three primary restrictions jointly detect the original coefficient map. -/
lemma coefficient_detected_by_two_three (u : R →ₗ[R] R)
    (h2 : integerPrimaryOverRingMap R 2 u = 0) (h3 : integerPrimaryOverRingMap R 3 u = 0) :
    u = 0 := by
  apply (integerPrimary_finite_map_zero_iff R Finset.univ supportScalars
    supportScalars_coprime supportProduct_annihilates u).2
  intro i hi
  fin_cases i
  · rw [integerPrimaryOverRingMap_eq_zero_iff] at h2 ⊢
    intro x hx
    exact h2 x ((integerPrimaryOverRing_pow_le R R 2 2) hx)
  · exact h3

/-- A single zero primary restriction fails to detect the actual nonzero coefficient map. -/
lemma one_support_is_insufficient :
    integerPrimaryOverRingMap R 3 coefficientThree = 0 ∧ coefficientThree ≠ 0 :=
  ⟨coefficientThree_primaryThree_zero, coefficients_nonzero.1⟩

/-- The original successor power-kernel vector for the first nonzero two-primary layer. -/
def layerVector : ((4 : ℤ) • (LinearMap.id : R →ₗ[R] R)).ker :=
  ⟨3, by norm_num [smul_eq_mul]⟩

/-- The actual first two-primary power-layer class retains that original vector. -/
def layerClass : integerPowerLayer R R 2 1 :=
  (integerPowerLayerSubmodule R R 2 1).mkQ layerVector

/-- The actual finite power-layer class is nonzero. -/
lemma layerClass_nonzero : layerClass ≠ 0 := by
  intro h
  have H : layerVector ∈ integerPowerLayerSubmodule R R 2 1 := by simpa [layerClass] using h
  change (2 : ℤ) • (3 : R) = 0 at H
  norm_num [smul_eq_mul] at H

/-- The original two-scalar law annihilates the nonzero actual power-layer class. -/
lemma layerClass_two_zero : (2 : ℤ) • layerClass = 0 :=
  integerPowerLayer_annihilated R R 2 1 layerClass

end MathlibExtTest.IntegerPrimaryZeroDivisorRing
