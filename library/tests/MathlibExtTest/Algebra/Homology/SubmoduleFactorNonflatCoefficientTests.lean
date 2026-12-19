/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.SubmoduleFactorIntegralBoundaryTests
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A genuine nonflat coefficient from the original filtration quotient

The coefficient module is the actual final quotient `ℤ/Q`. Its original
nonzero class of one is killed by two, proving intrinsic nonflatness. Tensoring
the original injective middle scalar-two coefficient with this module kills a
nonzero original pure tensor. The witness is read through the native bottom
quotient equivalence and tensor unitor; no expected tensor or kernel model is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open scoped TensorProduct

namespace MathlibExtTest.SubmoduleFactorNonflatCoefficient

open MathlibExtTest.SubmoduleFactorIntegralBoundary

/-- **The actual coefficient module is the original final filtration quotient.**
It has its native integral module action and no chosen quotient model.

Source: derived here.
-/
abbrev N := ℤ ⧸ Q

/-- **The actual coefficient module is intrinsically nonflat over the integers.**
Its original nonzero class of one is killed by the regular scalar two.
Native flat-module regular-scalar injectivity gives the contradiction.

Source: derived here.
-/
theorem final_quotient_nonflat : ¬ Module.Flat ℤ N := by
  intro hf
  letI := hf
  have hr : IsRegular (2 : ℤ) :=
    ⟨fun x y h => mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h,
      fun x y h => mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := N) hr
  change Function.Injective (fun x : N => (2 : ℤ) • x) at hi
  exact oneFinal_nonzero (hi (oneFinal_two_zero.trans (smul_zero (2 : ℤ)).symm))

/-- **The original tensor witness uses the final and middle classes of one.**
It lies in the actual tensor module of the filtration quotients.

Source: derived here.
-/
def w : N ⊗[ℤ] (ℤ ⧸ P) := oneFinal ⊗ₜ[ℤ] oneMiddle

/-- **The middle quotient has its existing native bottom-quotient reader.**
The reader is the native equivalence specialized to the actual zero submodule.

Source: derived here.
-/
abbrev middleReader : (ℤ ⧸ P) →ₗ[ℤ] ℤ :=
  (P.quotEquivOfEqBot rfl).toLinearMap

/-- **The native tensor reader sends the original witness to its nonzero final class.**
The reader first maps the original middle quotient to the integer module,
then uses the native tensor right unitor. The input stays in its original carrier.

Source: derived here.
-/
theorem w_reader :
    (TensorProduct.rid ℤ N)
      (TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N) middleReader w) = oneFinal := by
  rw [w, TensorProduct.map_tmul, LinearMap.id_apply]
  change (TensorProduct.rid ℤ N) (oneFinal ⊗ₜ[ℤ] (1 : ℤ)) = oneFinal
  rw [TensorProduct.rid_tmul, one_smul]

/-- **The actual pure tensor witness is nonzero in the original tensor module.**
Applying the native reader to a hypothetical zero would kill the original
nonzero final quotient class of one.

Source: derived here.
-/
theorem w_nonzero : w ≠ 0 := by
  intro hw
  have hr := congrArg (fun x : N ⊗[ℤ] (ℤ ⧸ P) =>
    (TensorProduct.rid ℤ N) (TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N) middleReader x)) hw
  rw [w_reader, map_zero, map_zero] at hr
  exact oneFinal_nonzero hr

/-- **Tensoring the original middle scalar-two coefficient kills the same nonzero witness.**
Native tensor balance moves the scalar to the actual final coefficient class,
where two annihilates it. No flatness or mapped-injectivity conclusion is assumed.

Source: derived here.
-/
theorem tensor_middle_two_w_zero :
    TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N) (coefficient 2).τ₂.hom w = 0 := by
  rw [w, TensorProduct.map_tmul, LinearMap.id_apply]
  change oneFinal ⊗ₜ[ℤ] ((coefficient 2).τ₂ oneMiddle) = 0
  rw [coefficient_middle_apply, TensorProduct.tmul_smul, oneFinal_two_zero,
    TensorProduct.zero_tmul]

/-- **The actual tensor coefficient destroys this original middle-map injectivity.**
The original middle coefficient is injective, but its tensor map identifies
the original nonzero witness with zero.

Source: derived here.
-/
theorem tensor_middle_two_not_injective :
    ¬ Function.Injective (TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N)
      (coefficient 2).τ₂.hom) := by
  intro hi
  exact w_nonzero (hi (by rw [tensor_middle_two_w_zero, map_zero]))

/-- **The original injectivity, genuine coefficient nonflatness and actual failure coexist.**
Every assertion uses the same original filtration module, quotient coefficient
and scalar-two middle map. Nonflatness alone is not used to infer the failure.

Source: derived here.
-/
theorem original_injective_and_actual_nonflat_failure :
    Function.Injective (coefficient 2).τ₂ ∧ ¬ Module.Flat ℤ N ∧
      ¬ Function.Injective (TensorProduct.map (LinearMap.id : N →ₗ[ℤ] N)
        (coefficient 2).τ₂.hom) :=
  ⟨coefficient_two_middle_injective, final_quotient_nonflat, tensor_middle_two_not_injective⟩

end MathlibExtTest.SubmoduleFactorNonflatCoefficient
