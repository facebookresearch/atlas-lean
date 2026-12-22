/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.KernelCoefficients
public import MathlibExt.Algebra.Module.IntegerPrimary.Orthogonality
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Original noncommutative ring coefficients on native integer primary support

The actual coefficient ring is the two-by-two matrix ring over `ZMod 12`, acting
on itself on the left. Right multiplication gives original ring-linear maps.
The native two-primary kernel vector has a nonzero coordinate three. Right
multiplication in the two original orders returns that vector in one order and
zero in the other. A nonzero square-zero coefficient and the actual three-primary
quotient show that neither commutativity nor a domain premise is being supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Submodule

namespace MathlibExtTest.IntegerPrimaryNoncommutativeRing

/-- The original noncommutative coefficient ring with zero divisors. -/
abbrev R := Matrix (Fin 2) (Fin 2) (ZMod 12)

/-- The first actual matrix coefficient. -/
def A : R := !![0, 1; 0, 0]

/-- The second actual matrix coefficient. -/
def B : R := !![0, 0; 1, 0]

/-- The original nonzero two-primary vector. -/
def originalVector : R := !![3, 0; 0, 0]

/-- The original four-scalar operator kills the actual matrix vector. -/
lemma originalVector_four_zero : (4 : ℤ) • originalVector = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [originalVector, smul_eq_mul]

/-- The original matrix vector has a nonzero coefficient three. -/
lemma originalVector_nonzero : originalVector ≠ 0 := by
  intro h
  have H := congrArg (fun x : R => x 0 0) h
  norm_num [originalVector] at H

/-- Right multiplication by the first original coefficient is ring-linear. -/
def rightA : R →ₗ[R] R where
  toFun x := x * A
  map_add' x y := add_mul x y A
  map_smul' a x := mul_assoc a x A

/-- Right multiplication by the second original coefficient is ring-linear. -/
def rightB : R →ₗ[R] R where
  toFun x := x * B
  map_add' x y := add_mul x y B
  map_smul' a x := mul_assoc a x B

/-- The first actual coefficient is nonzero and square zero. -/
lemma coefficientA_square_zero : A ≠ 0 ∧ A * A = 0 := by
  constructor
  · intro h
    have H := congrArg (fun x : R => x 0 1) h
    norm_num [A] at H
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]

/-- The original right-coefficient square is the actual zero map. -/
lemma rightA_square_zero : rightA.comp rightA = 0 := by
  ext x
  change (x * A) * A = 0
  rw [mul_assoc, coefficientA_square_zero.2, mul_zero]

/-- The actual categorical four-scalar map on the original ring-module object. -/
abbrev fourScalar : ModuleCat.of R R ⟶ ModuleCat.of R R := (4 : ℤ) • 𝟙 _

/-- The actual native categorical kernel vector uses the original scalar kernel chart. -/
def kernelVector : kernel fourScalar :=
  (ModuleCat.kernelIsoKer fourScalar).inv.hom
    ⟨originalVector, by change (4 : ℤ) • originalVector = 0; exact originalVector_four_zero⟩

/-- The native original kernel inclusion reads the actual matrix vector. -/
lemma kernelVector_readout : (kernel.ι fourScalar).hom kernelVector = originalVector := by
  have H := congrArg (fun f => f.hom
    (⟨originalVector, originalVector_four_zero⟩ : fourScalar.hom.ker))
    (ModuleCat.kernelIsoKer_inv_kernel_ι fourScalar)
  simpa [kernelVector, ModuleCat.hom_comp] using H

/-- The actual categorical scalar kernel maps to the native original two-primary support. -/
def primaryVector : integerPrimaryOverRing R R 2 :=
  (ModuleCat.integerPrimaryFromPowerKernel R R 2 2).hom kernelVector

/-- The primary chart retains the original nonzero matrix representative. -/
lemma primaryVector_value : (primaryVector : R) = originalVector := by
  have H := congrArg (fun f => f.hom kernelVector)
    (ModuleCat.integerPrimaryFromPowerKernel_subtype R R 2 2)
  simpa [primaryVector, ModuleCat.hom_comp, kernelVector_readout] using H

/-- The actual native two-primary vector is nonzero. -/
lemma primaryVector_nonzero : primaryVector ≠ 0 := by
  intro h
  have H := congrArg Subtype.val h
  rw [primaryVector_value] at H
  exact originalVector_nonzero H

/-- The first original coefficient retains a nonzero off-diagonal primary value. -/
lemma rightA_primary_detected :
    (integerPrimaryOverRingMap R 2 rightA primaryVector : R) 0 1 = 3 := by
  norm_num [integerPrimaryOverRingMap_apply, rightA, primaryVector_value,
    originalVector, A, Matrix.mul_apply, Fin.sum_univ_two]

/-- The original coefficient order returns the nonzero primary vector. -/
lemma rightB_after_rightA :
    integerPrimaryOverRingMap R 2 rightB
      (integerPrimaryOverRingMap R 2 rightA primaryVector) = primaryVector := by
  apply Subtype.ext
  rw [integerPrimaryOverRingMap_apply, integerPrimaryOverRingMap_apply, primaryVector_value]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightA, rightB, originalVector, A, B, Matrix.mul_apply, Fin.sum_univ_two]

/-- The reversed original coefficient order kills the same actual primary vector. -/
lemma rightA_after_rightB :
    integerPrimaryOverRingMap R 2 rightA
      (integerPrimaryOverRingMap R 2 rightB primaryVector) = 0 := by
  apply Subtype.ext
  rw [integerPrimaryOverRingMap_apply, integerPrimaryOverRingMap_apply, primaryVector_value]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightA, rightB, originalVector, A, B, Matrix.mul_apply, Fin.sum_univ_two]

/-- The two original coefficient orders are different on actual native primary support. -/
lemma original_order_is_essential :
    (integerPrimaryOverRingMap R 2 rightB).comp (integerPrimaryOverRingMap R 2 rightA) ≠
      (integerPrimaryOverRingMap R 2 rightA).comp (integerPrimaryOverRingMap R 2 rightB) := by
  intro h
  have H := LinearMap.congr_fun h primaryVector
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rightB_after_rightA, rightA_after_rightB] at H
  exact primaryVector_nonzero H

/-- The actual original three-primary quotient class of the native two-primary vector. -/
def quotientVector : R ⧸ integerPrimaryOverRing R R 3 :=
  (integerPrimaryOverRing R R 3).mkQ originalVector

/-- Original support orthogonality proves the actual quotient class nonzero. -/
lemma quotientVector_nonzero : quotientVector ≠ 0 := by
  intro h
  have h3 : originalVector ∈ integerPrimaryOverRing R R 3 := by simpa [quotientVector] using h
  have h2 : originalVector ∈ integerPrimaryOverRing R R 2 := by
    exact (integerPrimaryOverRing_mem_iff R R 2 originalVector).2
      ⟨2, by simpa only [show (2 : ℤ) ^ 2 = 4 by norm_num] using originalVector_four_zero⟩
  exact originalVector_nonzero
    (integerPrimaryOverRing_coprime_zero R R 2 3 ⟨-1, 1, by norm_num⟩ originalVector h2 h3)

/-- The actual native quotient coefficient map retains its original matrix representative. -/
lemma quotient_rightA_characteristic :
    integerPrimaryQuotientMap R 3 rightA quotientVector =
      (integerPrimaryOverRing R R 3).mkQ (originalVector * A) := by
  simp [quotientVector, rightA]

end MathlibExtTest.IntegerPrimaryNoncommutativeRing
