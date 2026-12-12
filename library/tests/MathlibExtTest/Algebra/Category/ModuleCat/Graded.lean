/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Graded
import Mathlib.RingTheory.MvPolynomial.Homogeneous
meta import Mathlib.Tactic.NormNum

/-!
# Graded shifts and nonzero homogeneous fractions in two variables

The total-degree grading on `ℚ[x₀,x₁]` supplies the regular graded module.
Multiplication by `x₀` carries the element `x₁` from `R(0)` to `R(1)` and gives
`x₀x₁`, which is nonzero. Negative components vanish.

Localization at powers of the constant polynomial `2` has distinct representatives
`1/1` and `2/2` for the same nonzero degree-zero class. The tests consume the category,
preadditive, quotient-group and homogeneous-localization module instances directly.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory GradedModuleCat MvPolynomial
open scoped GradedModuleCat DirectSum

namespace MathlibExtTest.GradedModules

private abbrev R := MvPolynomial (Fin 2) ℚ
private abbrev A := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ

local instance : GradedAlgebra A := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)

private abbrev regular := GradedModuleCat.gradedRingObject (𝒜 := A)
private abbrev x0 : R := MvPolynomial.X 0
private abbrev x1 : R := MvPolynomial.X 1
private abbrev two : R := MvPolynomial.C 2
private abbrev S : Submonoid R := Submonoid.powers two
private abbrev L := HomogeneousLocalizationModule (𝒜 := A) regular S

private def fractionOne : HomogeneousFraction (𝒜 := A) regular S where
  deg := 0
  m := (1 : R)
  m_mem := by
    change (1 : R) ∈ GradedModuleCat.gradedRingObjectGrade (𝒜 := A) 0
    rw [GradedModuleCat.gradedRingObject_grade_of_nonneg 0 (by norm_num)]
    exact MvPolynomial.isHomogeneous_one (σ := Fin 2) (R := ℚ)
  s := 1
  s_mem := MvPolynomial.isHomogeneous_one (σ := Fin 2) (R := ℚ)
  s_in_S := S.one_mem

private def fractionTwo : HomogeneousFraction (𝒜 := A) regular S where
  deg := 0
  m := two
  m_mem := by
    change two ∈ GradedModuleCat.gradedRingObjectGrade (𝒜 := A) 0
    rw [GradedModuleCat.gradedRingObject_grade_of_nonneg 0 (by norm_num)]
    exact MvPolynomial.isHomogeneous_C (σ := Fin 2) (R := ℚ) 2
  s := two
  s_mem := MvPolynomial.isHomogeneous_C (σ := Fin 2) (R := ℚ) 2
  s_in_S := Submonoid.mem_powers two

private abbrev classOne : L := HomogeneousLocalizationModule.mk fractionOne
private abbrev classTwo : L := HomogeneousLocalizationModule.mk fractionTwo

private lemma two_ne_zero : two ≠ 0 := by
  intro h
  have hc := congrArg (fun p : R => p.coeff (0 : Fin 2 →₀ ℕ)) h
  norm_num [two] at hc

private lemma denominator_ne_zero (t : R) (ht : t ∈ S) : t ≠ 0 := by
  obtain ⟨n, rfl⟩ := ht
  exact pow_ne_zero n two_ne_zero

private lemma classes_equal : classOne = classTwo := by
  apply Quotient.sound
  refine ⟨1, S.one_mem, ?_⟩
  dsimp only [fractionOne, fractionTwo]
  change (1 : R) • (two • (1 : R) - (1 : R) • two) = 0
  simp only [smul_eq_mul, mul_one, one_mul, sub_self]

private lemma classOne_ne_zero : classOne ≠ 0 := by
  intro h
  have hrel := Quotient.exact h
  obtain ⟨t, ht, hz⟩ := hrel
  have ht0 : t = 0 := by
    dsimp only [fractionOne] at hz
    change t • ((1 : R) • (1 : R) - (1 : R) • (0 : R)) = 0 at hz
    simpa only [smul_eq_mul, one_mul, mul_zero, sub_zero, mul_one] using hz
  exact denominator_ne_zero t ht ht0

example : Category (GradedModuleCat (𝒜 := A)) := inferInstance

example : Preadditive (GradedModuleCat (𝒜 := A)) := inferInstance

example : AddCommGroup L := inferInstance

example : Module (HomogeneousLocalization A S) L := inferInstance

example : regular.carrier = R := GradedModuleCat.gradedRingObject_carrier

example : regular.grade (-1) = ⊥ := by
  rw [GradedModuleCat.gradedRingObject_grade]
  exact GradedModuleCat.gradedRingObject_grade_of_neg (-1) (by norm_num)

example (n i : ℤ) : ((GradedModuleCat.shift n).obj regular).grade i =
    regular.grade (i + n) := rfl

private def multiplyX0 :=
  GradedModuleCat.shiftRingSmulHom (𝒜 := A) 0 1
    ⟨x0, MvPolynomial.isHomogeneous_X (R := ℚ) 0⟩

example : (multiplyX0.val : R →ₗ[R] R) x1 = x0 * x1 := rfl

example : (multiplyX0.val : R →ₗ[R] R) x1 ≠ 0 := by
  change x0 * x1 ≠ 0
  apply mul_ne_zero
  · exact MvPolynomial.X_ne_zero 0
  · exact MvPolynomial.X_ne_zero 1

example : fractionOne ≠ fractionTwo := by
  intro h
  have hs := congrArg HomogeneousFraction.s h
  have hc := congrArg (fun p : R => p.coeff (0 : Fin 2 →₀ ℕ)) hs
  norm_num [fractionOne, fractionTwo, two] at hc

example : classOne = classTwo ∧ classOne ≠ 0 := ⟨classes_equal, classOne_ne_zero⟩

example : classTwo ≠ 0 := classes_equal ▸ classOne_ne_zero

example : classOne + 0 = classOne := add_zero classOne

example : (1 : HomogeneousLocalization A S) • classOne = classOne := one_smul _ _


private abbrev shiftedRegular := (GradedModuleCat.shift (𝒜 := A) 2).obj regular

private lemma shifted_x1_mem : x1 ∈ shiftedRegular.grade (-1) := by
  change x1 ∈ GradedModuleCat.gradedRingObjectGrade (𝒜 := A) 1
  rw [GradedModuleCat.gradedRingObject_grade_of_nonneg 1 (by decide)]
  exact MvPolynomial.isHomogeneous_X (R := ℚ) 1

private lemma shifted_product_mem : x0 * x1 ∈ shiftedRegular.grade 0 := by
  change x0 * x1 ∈ GradedModuleCat.gradedRingObjectGrade (𝒜 := A) 2
  rw [GradedModuleCat.gradedRingObject_grade_of_nonneg 2 (by decide)]
  have hx0 : x0 ∈ A 1 := MvPolynomial.isHomogeneous_X (R := ℚ) 0
  have hx1 : x1 ∈ A 1 := MvPolynomial.isHomogeneous_X (R := ℚ) 1
  have hmul : x0 * x1 ∈ A (1 + 1) := SetLike.mul_mem_graded hx0 hx1
  exact hmul

private def shiftedPieces : ⨁ i, shiftedRegular.grade i :=
  letI : DirectSum.Decomposition shiftedRegular.grade := shiftedRegular.decomposition
  DirectSum.decompose shiftedRegular.grade (x1 + x0 * x1)

private lemma shiftedPieces_value : shiftedPieces =
    DirectSum.of _ (-1) ⟨x1, shifted_x1_mem⟩ +
      DirectSum.of _ 0 ⟨x0 * x1, shifted_product_mem⟩ := by
  letI : DirectSum.Decomposition shiftedRegular.grade := shiftedRegular.decomposition
  let x : shiftedRegular.carrier := x1
  let y : shiftedRegular.carrier := x0 * x1
  let D : shiftedRegular.carrier →+ ⨁ i, shiftedRegular.grade i :=
    (DirectSum.decomposeAddEquiv shiftedRegular.grade).toAddMonoidHom
  have hx : x ∈ shiftedRegular.grade (-1) := shifted_x1_mem
  have hy : y ∈ shiftedRegular.grade 0 := shifted_product_mem
  have hdx : D x = DirectSum.of _ (-1) ⟨x, hx⟩ :=
    DirectSum.decompose_of_mem (ℳ := shiftedRegular.grade) hx
  have hdy : D y = DirectSum.of _ 0 ⟨y, hy⟩ :=
    DirectSum.decompose_of_mem (ℳ := shiftedRegular.grade) hy
  change D (x + y) = DirectSum.of _ (-1) ⟨x, hx⟩ + DirectSum.of _ 0 ⟨y, hy⟩
  exact (D.map_add x y).trans
    (congrArg₂ (fun a b : ⨁ i, shiftedRegular.grade i => a + b) hdx hdy)

private def shiftedCarrier : shiftedRegular.carrier →+ R where
  toFun x := show R from x
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev shiftedCoordinate (i : ℤ) : R :=
  shiftedCarrier (shiftedPieces i).val

private lemma shifted_minus_one_value : shiftedCoordinate (-1) = x1 := by
  change shiftedCarrier (shiftedPieces (-1)).val = x1
  rw [shiftedPieces_value]
  simp [shiftedCarrier, DirectSum.add_apply, DirectSum.of_eq_of_ne]
  rfl

private lemma shifted_zero_value : shiftedCoordinate 0 = x0 * x1 := by
  change shiftedCarrier (shiftedPieces 0).val = x0 * x1
  rw [shiftedPieces_value]
  simp [shiftedCarrier, DirectSum.add_apply, DirectSum.of_eq_of_ne]
  rfl

example : shiftedPieces =
    DirectSum.of _ (-1) ⟨x1, shifted_x1_mem⟩ +
      DirectSum.of _ 0 ⟨x0 * x1, shifted_product_mem⟩ := shiftedPieces_value

example : shiftedCoordinate (-1) = x1 ∧ shiftedCoordinate 0 = x0 * x1 ∧
    shiftedCoordinate (-1) ≠ 0 ∧ shiftedCoordinate 0 ≠ 0 := by
  refine ⟨shifted_minus_one_value, shifted_zero_value, ?_, ?_⟩
  · rw [shifted_minus_one_value]
    exact MvPolynomial.X_ne_zero 1
  · rw [shifted_zero_value]
    exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)

namespace ZeroDivisorLocalization

private abbrev P := ℚ × ℚ
private def zeroGrade (n : ℕ) : AddSubgroup P := if n = 0 then ⊤ else ⊥

private def toZeroGrade : P →+ zeroGrade 0 where
  toFun x := ⟨x, by simp [zeroGrade]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def zeroDecompose : P →+ ⨁ n, zeroGrade n :=
  (DirectSum.of (fun n => zeroGrade n) 0).comp toZeroGrade

private instance zeroGradeRing : GradedRing zeroGrade where
  one_mem := by simp [zeroGrade]
  mul_mem := by
    intro i j x y hx hy
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [zeroGrade]
      · have hy0 : y = 0 :=
          (AddSubgroup.mem_bot).mp (by simpa only [zeroGrade, if_neg hj] using hy)
        rw [hy0, mul_zero]
        exact (zeroGrade (0 + j)).zero_mem
    · have hx0 : x = 0 :=
        (AddSubgroup.mem_bot).mp (by simpa only [zeroGrade, if_neg hi] using hx)
      rw [hx0, zero_mul]
      exact (zeroGrade (i + j)).zero_mem
  decompose' := zeroDecompose
  left_inv := by
    intro x
    change DirectSum.coeAddMonoidHom zeroGrade (DirectSum.of _ 0 (toZeroGrade x)) = x
    exact DirectSum.coeAddMonoidHom_of zeroGrade 0 (toZeroGrade x)
  right_inv := by
    intro x
    change zeroDecompose (DirectSum.coeAddMonoidHom zeroGrade x) = x
    refine DirectSum.induction_on x ?_ ?_ ?_
    · simp only [map_zero]
    · intro n v
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hn : n = 0
      · subst n
        change DirectSum.of (fun n => zeroGrade n) 0 (toZeroGrade (v : P)) =
          DirectSum.of (fun n => zeroGrade n) 0 v
        exact congrArg (DirectSum.of (fun n => zeroGrade n) 0)
          (show toZeroGrade (v : P) = v by
            apply Subtype.ext
            rfl)
      · have hv0 : (v : P) = 0 :=
          (AddSubgroup.mem_bot).mp (by simpa only [zeroGrade, if_neg hn] using v.property)
        have hv : v = 0 := Subtype.ext hv0
        rw [hv]
        simp only [ZeroMemClass.coe_zero, map_zero]
    · intro x y hx hy
      simp only [map_add, hx, hy]

private abbrev e : P := (1, 0)
private abbrev denominators : Submonoid P := Submonoid.powers e
private abbrev zeroRegular := GradedModuleCat.gradedRingObject (𝒜 := zeroGrade)
private abbrev Q := HomogeneousLocalizationModule (𝒜 := zeroGrade) zeroRegular denominators

private def unitFraction : HomogeneousFraction (𝒜 := zeroGrade) zeroRegular denominators where
  deg := 0
  m := (1 : P)
  m_mem := by
    change (1 : P) ∈ GradedModuleCat.gradedRingObjectGrade (𝒜 := zeroGrade) 0
    rw [GradedModuleCat.gradedRingObject_grade_of_nonneg 0 (by decide)]
    change (1 : P) ∈ zeroGrade 0
    simp [zeroGrade]
  s := 1
  s_mem := by simp [zeroGrade]
  s_in_S := denominators.one_mem

private def idempotentFraction :
    HomogeneousFraction (𝒜 := zeroGrade) zeroRegular denominators where
  deg := 0
  m := e
  m_mem := by
    change e ∈ GradedModuleCat.gradedRingObjectGrade (𝒜 := zeroGrade) 0
    rw [GradedModuleCat.gradedRingObject_grade_of_nonneg 0 (by decide)]
    change e ∈ zeroGrade 0
    simp [zeroGrade]
  s := 1
  s_mem := by simp [zeroGrade]
  s_in_S := denominators.one_mem

private abbrev unitClass : Q := HomogeneousLocalizationModule.mk unitFraction
private abbrev idempotentClass : Q := HomogeneousLocalizationModule.mk idempotentFraction

private lemma denominator_first (s : P) (hs : s ∈ denominators) : s.1 = 1 := by
  obtain ⟨n, rfl⟩ := hs
  simp [e]

private def firstCoordinate : Q → ℚ :=
  Quotient.lift (fun c : HomogeneousFraction (𝒜 := zeroGrade) zeroRegular denominators =>
    (c.m : P).1) (by
      intro a b hab
      obtain ⟨t, ht, hz⟩ := hab
      have ht1 := denominator_first t ht
      have ha1 := denominator_first a.s a.s_in_S
      have hb1 := denominator_first b.s b.s_in_S
      have h := congrArg (fun z : P => z.1) hz
      change t.1 * (b.s.1 * (a.m : P).1 - a.s.1 * (b.m : P).1) = 0 at h
      have hsub : (a.m : P).1 - (b.m : P).1 = 0 := by
        simpa only [ht1, ha1, hb1, one_mul] using h
      exact sub_eq_zero.mp hsub)

private lemma coordinate_unit : firstCoordinate unitClass = 1 := rfl
private lemma coordinate_idempotent : firstCoordinate idempotentClass = 1 := rfl
private lemma coordinate_zero : firstCoordinate 0 = 0 := rfl

private lemma unitClass_ne_zero : unitClass ≠ 0 := by
  intro hz
  have h := congrArg firstCoordinate hz
  rw [coordinate_unit, coordinate_zero] at h
  exact one_ne_zero h

private lemma weak_classes_equal : unitClass = idempotentClass := by
  apply Quotient.sound
  refine ⟨e, Submonoid.mem_powers e, ?_⟩
  change e * ((1 : P) * 1 - (1 : P) * e) = 0
  apply Prod.ext <;> norm_num [e]

private def double : HomStruct (𝒜 := zeroGrade) zeroRegular zeroRegular :=
  ⟨(LinearMap.id : P →ₗ[P] P) + LinearMap.id, by
    intro i x hx
    change x + x ∈ zeroRegular.grade i
    exact (zeroRegular.grade i).add_mem hx hx⟩

private lemma mapped_unit_value : firstCoordinate
    (HomogeneousLocalizationModule.map double denominators unitClass) = 2 := by
  change (((1 : P) + 1).1 : ℚ) = 2
  norm_num

private lemma mapped_idempotent_value : firstCoordinate
    (HomogeneousLocalizationModule.map double denominators idempotentClass) = 2 := by
  change ((e + e).1 : ℚ) = 2
  norm_num [e]

example : (1 : P) - e ≠ 0 ∧ e * ((1 : P) - e) = 0 ∧ e ∈ denominators := by
  refine ⟨?_, ?_, Submonoid.mem_powers e⟩
  · intro hz
    have h := congrArg (fun z : P => z.2) hz
    norm_num [e] at h
  · apply Prod.ext <;> norm_num [e]

example : unitFraction ≠ idempotentFraction ∧ unitClass = idempotentClass ∧
    firstCoordinate unitClass = 1 ∧ unitClass ≠ 0 := by
  refine ⟨?_, weak_classes_equal, coordinate_unit, unitClass_ne_zero⟩
  intro hz
  have h := congrArg (fun c => (c.m : P).2) hz
  norm_num [unitFraction, idempotentFraction, e] at h

example : HomogeneousLocalizationModule.map double denominators unitClass =
    HomogeneousLocalizationModule.map double denominators idempotentClass ∧
    firstCoordinate (HomogeneousLocalizationModule.map double denominators unitClass) = 2 ∧
    firstCoordinate (HomogeneousLocalizationModule.map double denominators idempotentClass) = 2 ∧
    HomogeneousLocalizationModule.map double denominators unitClass ≠ 0 := by
  refine ⟨congrArg (HomogeneousLocalizationModule.map double denominators)
    weak_classes_equal, mapped_unit_value, mapped_idempotent_value, ?_⟩
  intro hz
  have h := congrArg firstCoordinate hz
  rw [mapped_unit_value, coordinate_zero] at h
  norm_num at h

end ZeroDivisorLocalization

end MathlibExtTest.GradedModules
