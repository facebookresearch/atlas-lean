/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveScalarExtension
public import Mathlib.Algebra.DualNumber
public import MathlibExt.LinearAlgebra.TensorProduct.FiniteProjectiveCoefficients
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic

/-!
# Dual numbers and their augmentation module

Put S = ℤ[ε]/(ε²) and give ℤ its S-action through augmentation.
As ℤ-modules, S is free of rank two with basis 1, ε, and the
augmentation module is free of rank one.

Tensoring the inclusion x ↦ xε with the augmentation module kills
the nonzero tensor 1 ⊗ 1. Thus the augmentation module is not flat over S.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct DualNumber

namespace MathlibExtTest.DualNumberScalarCoefficientFixture

abbrev S := DualNumber ℤ

def scalar : ℤ →+* S := TrivSqZeroExt.inlHom ℤ ℤ
def augmentation : S →+* ℤ := (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom

abbrev scalarModule := ModuleCat.FiniteProjectiveScalarExtension.scalarModule scalar
abbrev coefficient : ModuleCat S :=
  (ModuleCat.restrictScalars augmentation).obj (ModuleCat.of ℤ ℤ)
abbrev restrictedCoefficient :=
  ModuleCat.FiniteProjectiveRestrictedTensorLimits.restricted scalar coefficient

/-- Coordinates in the ℤ-basis 1, ε of the dual-number algebra. -/
def scalarCoordinates : scalarModule ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun s := ![TrivSqZeroExt.fst s, TrivSqZeroExt.snd s]
  invFun x := TrivSqZeroExt.inl (x 0) + TrivSqZeroExt.inr (x 1)
  left_inv s := TrivSqZeroExt.inl_fst_add_inr_snd_eq (s : S)
  right_inv x := by
    funext i
    fin_cases i
    · change x 0 + 0 = x 0
      exact add_zero _
    · change 0 + x 1 = x 1
      exact zero_add _
  map_add' s t := by
    funext i
    fin_cases i <;> rfl
  map_smul' r s := by
    funext i
    fin_cases i
    · rfl
    · change r * TrivSqZeroExt.snd (s : S) + 0 * TrivSqZeroExt.fst (s : S) =
        r * TrivSqZeroExt.snd (s : S)
      simp only [zero_mul, add_zero]

/-- The finite dual basis associated to the basis 1, ε. -/
def scalarDualBasis : Module.FiniteDualBasis (R := ℤ) (M := scalarModule) where
  width := 2
  vector j := scalarCoordinates.symm (Pi.single j 1)
  coordinate := scalarCoordinates.toLinearMap
  reconstruct s := by
    apply scalarCoordinates.injective
    rw [map_sum]
    simp only [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> simp [Fin.sum_univ_two, Pi.single_apply]

instance scalar_finite : Module.Finite ℤ scalarModule :=
  Module.Finite.of_surjective scalarCoordinates.symm.toLinearMap scalarCoordinates.symm.surjective

instance scalar_projective : Module.Projective ℤ scalarModule :=
  Module.Projective.of_equiv scalarCoordinates.symm

/-- The augmentation module restricts along ℤ → S to the usual integer module. -/
def coefficientCoordinates : restrictedCoefficient ≃ₗ[ℤ] ℤ where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change augmentation (scalar r) • (x : ℤ) = r • (x : ℤ)
    rfl

instance coefficient_finite : Module.Finite ℤ restrictedCoefficient :=
  Module.Finite.of_surjective coefficientCoordinates.symm.toLinearMap
    coefficientCoordinates.symm.surjective

instance coefficient_projective : Module.Projective ℤ restrictedCoefficient :=
  Module.Projective.of_equiv coefficientCoordinates.symm

/-- The S-linear augmentation map S → ℤ. -/
def quotient : ModuleCat.of S S ⟶ coefficient := by
  letI : Module S ℤ := Module.compHom ℤ augmentation
  exact ModuleCat.ofHom (X := S) (Y := ℤ)
    { toFun s := augmentation s
      map_add' s t := augmentation.map_add s t
      map_smul' s t := augmentation.map_mul s t }

/-- The S-linear inclusion x ↦ xε of the augmentation module into the ε-ideal. -/
def epsilonInclusion : coefficient →ₗ[S] S := by
  letI : Module S ℤ := Module.compHom ℤ augmentation
  change ℤ →ₗ[S] S
  refine { toFun := TrivSqZeroExt.inr, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    change (TrivSqZeroExt.inr (x + y) : S) = TrivSqZeroExt.inr x + TrivSqZeroExt.inr y
    rw [TrivSqZeroExt.inr_add ℤ]
  · intro s x
    change (TrivSqZeroExt.inr (augmentation s * x) : S) = s * TrivSqZeroExt.inr x
    apply TrivSqZeroExt.ext
    · change 0 = TrivSqZeroExt.fst s * 0
      exact (mul_zero _).symm
    · change TrivSqZeroExt.fst s * x = TrivSqZeroExt.fst s * x + TrivSqZeroExt.snd s * 0
      simp only [mul_zero, add_zero]

theorem epsilonInclusion_injective : Function.Injective epsilonInclusion := by
  intro x y h
  change (TrivSqZeroExt.inr (x : ℤ) : S) = TrivSqZeroExt.inr (y : ℤ) at h
  exact TrivSqZeroExt.inr_injective h

private def multiply : coefficient →ₗ[S] coefficient →ₗ[S] coefficient := by
  letI : Module S ℤ := Module.compHom ℤ augmentation
  change ℤ →ₗ[S] ℤ →ₗ[S] ℤ
  exact
    { toFun x :=
        { toFun y := x * y
          map_add' y z := mul_add x y z
          map_smul' s y := by
            change x * (augmentation s * y) = augmentation s * (x * y)
            ring }
      map_add' x y := by
        apply LinearMap.ext
        intro z
        exact add_mul x y z
      map_smul' s x := by
        apply LinearMap.ext
        intro y
        change (augmentation s * x) * y = augmentation s * (x * y)
        exact mul_assoc _ _ _ }

private theorem one_tensor_one_nonzero :
    (show coefficient from (1 : ℤ)) ⊗ₜ[S] (show coefficient from (1 : ℤ)) ≠ 0 := by
  let one : coefficient := (1 : ℤ)
  change one ⊗ₜ[S] one ≠ 0
  intro h
  let read : coefficient ⊗[S] coefficient →ₗ[S] coefficient := TensorProduct.lift multiply
  have hone : read (one ⊗ₜ[S] one) = (1 : ℤ) := by
    change (TensorProduct.lift multiply) (one ⊗ₜ[S] one) = (1 : ℤ)
    rw [TensorProduct.lift.tmul] <;> exact one_mul (1 : ℤ)
  have hzero : read 0 = (0 : ℤ) := read.map_zero
  have hread : read (one ⊗ₜ[S] one) = read 0 := congrArg read h
  have hnonzero : (1 : ℤ) ≠ 0 := by decide
  exact hnonzero (hone.symm.trans (hread.trans hzero))

/-- Tensoring the ε-ideal inclusion with the augmentation module sends 1 ⊗ 1 to zero. -/
theorem tensor_epsilon_kills_one :
    epsilonInclusion.lTensor coefficient
      ((show coefficient from (1 : ℤ)) ⊗ₜ[S] (show coefficient from (1 : ℤ))) = 0 := by
  let one : coefficient := (1 : ℤ)
  let e : S := TrivSqZeroExt.inr (1 : ℤ)
  change one ⊗ₜ[S] e = 0
  have hz : e • one = 0 := by
    change augmentation e * (1 : ℤ) = (0 : ℤ)
    rfl
  have he : e • (1 : S) = e := mul_one e
  have h : (e • one) ⊗ₜ[S] (1 : S) = one ⊗ₜ[S] (e • (1 : S)) :=
    TensorProduct.smul_tmul (R := S) (R' := S) e one (1 : S)
  rw [hz, TensorProduct.zero_tmul, he] at h
  exact h.symm

/-- The augmentation module is not flat over the dual-number algebra. -/
theorem coefficient_nonflat : ¬ Module.Flat S coefficient := by
  intro h
  letI : Module.Flat S coefficient := h
  have hi : Function.Injective (epsilonInclusion.lTensor coefficient) :=
    Module.Flat.lTensor_preserves_injective_linearMap epsilonInclusion epsilonInclusion_injective
  exact one_tensor_one_nonzero (hi (by simpa only [map_zero] using tensor_epsilon_kills_one))

example : Module.Finite ℤ scalarModule := inferInstance
example : Module.Projective ℤ scalarModule := inferInstance
example : Module.Finite ℤ restrictedCoefficient := inferInstance
example : Module.Projective ℤ restrictedCoefficient := inferInstance
example : ¬ Module.Flat S coefficient := coefficient_nonflat
example : quotient (TrivSqZeroExt.inl (3 : ℤ)) = (3 : ℤ) := by
  change augmentation (TrivSqZeroExt.inl (3 : ℤ)) = (3 : ℤ)
  rfl
example : quotient (ε : S) = (0 : ℤ) := by
  change augmentation (ε : S) = (0 : ℤ)
  rfl

end MathlibExtTest.DualNumberScalarCoefficientFixture
