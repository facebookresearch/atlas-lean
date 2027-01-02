/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Perm.IntegralConvolutionCyclicNorm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Signed coefficients of the two-label convolution and cyclic norm

For a tail of length one, the identity permutation and the swap contribute opposite nonzero
coefficients in the integral group ring.
-/

public section
noncomputable section

open Equiv Equiv.Perm
open scoped BigOperators

namespace IntegralConvolutionCyclicNormTests

private theorem oneLetterConvolution :
    integralConvolutionElement ℤ 1 2 = (2 : ℤ) • (1 : MonoidAlgebra ℤ (Perm (Fin 1))) := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro σ
  have hσ : σ = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
  subst σ
  have hdescent : descentNumber (1 : Perm (Fin 1)) = 0 :=
    (descentNumber_eq_zero_iff _).mpr rfl
  rw [integralConvolutionElement_coefficient_succ]
  norm_num [hdescent, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
    MonoidAlgebra.coeff_single, zsmul_eq_mul]

private theorem degreeOneConvolutionNorm :
    integralConvolutionElement ℤ 2 2 * signedCyclicNormElement ℤ 1 =
      (4 : ℤ) • signedCyclicNormElement ℤ 1 := by
  calc
    _ = (2 : ℤ) • (2 : ℤ) • signedCyclicNormElement ℤ 1 := by
      rw [integralConvolutionElement_two_norm ℤ 1, oneLetterConvolution, map_smul, map_one,
        mul_smul_comm, mul_one]
    _ = _ := by
      rw [smul_smul, show (2 : ℤ) * 2 = 4 by decide]

private theorem rotationTwo :
    finRotate 2 = Equiv.swap (0 : Fin 2) 1 := by
  apply Equiv.ext
  intro i
  fin_cases i
  · change finRotate 2 (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0
    simpa only [finRotate_apply, Equiv.swap_apply_left] using
      (show (0 : Fin 2) + 1 = 1 by decide)
  · change finRotate 2 (1 : Fin 2) = Equiv.swap (0 : Fin 2) 1 1
    simpa only [finRotate_apply, Equiv.swap_apply_right] using
      (show (1 : Fin 2) + 1 = 0 by decide)

private theorem swap_ne_identity : Equiv.swap (0 : Fin 2) 1 ≠ (1 : Perm (Fin 2)) := by
  intro h
  have hh := congrArg (fun π : Perm (Fin 2) => π (0 : Fin 2)) h
  change Equiv.swap (0 : Fin 2) 1 0 = 0 at hh
  have h10 : (1 : Fin 2) = 0 := by simpa only [Equiv.swap_apply_left] using hh
  exact (by decide : (1 : Fin 2) ≠ 0) h10

private theorem degreeOneSignedNorm :
    signedCyclicNormElement ℤ 1 =
      MonoidAlgebra.single (1 : Perm (Fin 2)) 1 +
        MonoidAlgebra.single (Equiv.swap (0 : Fin 2) 1) (-1) := by
  have hsign : (Equiv.swap (0 : Fin 2) 1).sign = -1 :=
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  simp [signedCyclicNormElement, Fin.sum_univ_two, rotationTwo, hsign]

/-- The two-letter convolution followed by the cyclic norm has coefficient `4` at the identity. -/
theorem identityCoefficient :
    (integralConvolutionElement ℤ 2 2 * signedCyclicNormElement ℤ 1).coeff 1 = 4 := by
  rw [degreeOneConvolutionNorm, degreeOneSignedNorm, smul_add,
    MonoidAlgebra.smul_single, MonoidAlgebra.smul_single]
  norm_num [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    swap_ne_identity, Ne.symm swap_ne_identity, zsmul_eq_mul]

/-- The same product has coefficient `-4` at the nonidentity permutation. -/
theorem swapCoefficient :
    (integralConvolutionElement ℤ 2 2 * signedCyclicNormElement ℤ 1).coeff
      (Equiv.swap (0 : Fin 2) 1) = -4 := by
  rw [degreeOneConvolutionNorm, degreeOneSignedNorm, smul_add,
    MonoidAlgebra.smul_single, MonoidAlgebra.smul_single]
  norm_num [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    swap_ne_identity, Ne.symm swap_ne_identity, zsmul_eq_mul]

end IntegralConvolutionCyclicNormTests
