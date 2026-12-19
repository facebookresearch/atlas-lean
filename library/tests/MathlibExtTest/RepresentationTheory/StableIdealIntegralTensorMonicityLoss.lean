/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.RepresentationTheory.ZModEightStableIdealPowerProductControls
public import MathlibExt.RepresentationTheory.StableIdealGradedScalarBounds
public meta import Lean.Elab.Tactic.Omega

/-!
# Tensor monicity loss for a nonzero ideal-power coefficient

Multiplication by two is injective on the integers. Tensoring it with the
nonzero coefficient `(2)/(4)` from `ZMod 8` gives the zero map. The pure tensor
`1 ⊗ [2]` survives, as the tensor left unitor sends it to `[2]`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace StableIdealIntegralTensorMonicityLoss

open Representation.StableIdealPowerProducts
open ZModEightStableIdealPowerProductControls
open scoped TensorProduct

/-- The first ideal-power coefficient of `(2)` in `ZMod 8`. -/
abbrev M := gradedPiece ℤ I 1

/-- Multiplication by two on the integers. -/
def twiceInteger : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

/-- Multiplication by two is injective on the integer module. -/
theorem twiceInteger_injective : Function.Injective twiceInteger := by
  intro x y h
  change 2 * x = 2 * y at h
  omega

/-- The image of the integer two lies in the ideal `(2)`. -/
lemma two_mem_ideal : algebraMap ℤ R (2 : ℤ) ∈ I := by
  change (2 : R) ∈ I
  exact Ideal.mem_span_singleton_self (2 : R)

/-- Integer two annihilates the first ideal-power quotient. -/
theorem two_smul_coefficient (x : M) : (2 : ℤ) • x = 0 :=
  scalar_graded_zero ℤ I 2 two_mem_ideal 1 x

/-- Tensoring the injective integer-two map with the first ideal-power coefficient gives
 the zero map. -/
theorem tensor_twice_zero :
    TensorProduct.map twiceInteger (LinearMap.id : M →ₗ[ℤ] M) = 0 := by
  apply TensorProduct.ext
  intro r x
  change ((2 : ℤ) • r) ⊗ₜ[ℤ] x = 0
  rw [TensorProduct.smul_tmul, two_smul_coefficient, TensorProduct.tmul_zero]

/-- The pure tensor `1 ⊗ [2]` is nonzero before applying the coefficient tensor map. -/
theorem one_tensor_twoClass_ne_zero : (1 : ℤ) ⊗ₜ[ℤ] twoClass ≠ (0 : ℤ ⊗[ℤ] M) := by
  intro h
  have hu := congrArg (fun z : ℤ ⊗[ℤ] M => TensorProduct.lid ℤ M z) h
  have hz : twoClass = 0 := by
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using hu
  exact twoClass_ne_zero hz

/-- The coefficient tensor map is not injective, although the integer map is. -/
theorem tensor_twice_not_injective :
    ¬ Function.Injective (TensorProduct.map twiceInteger (LinearMap.id : M →ₗ[ℤ] M)) := by
  intro h
  have heq :
      TensorProduct.map twiceInteger (LinearMap.id : M →ₗ[ℤ] M)
          ((1 : ℤ) ⊗ₜ[ℤ] twoClass) =
        TensorProduct.map twiceInteger (LinearMap.id : M →ₗ[ℤ] M) 0 := by
    simp only [tensor_twice_zero, LinearMap.zero_apply]
  exact one_tensor_twoClass_ne_zero (h heq)

/-- The integer map and the nonzero tensor class witness a loss of monicity. -/
theorem original_injective_tensor_zero_nonzero_class :
    Function.Injective twiceInteger ∧
      TensorProduct.map twiceInteger (LinearMap.id : M →ₗ[ℤ] M) = 0 ∧
      (1 : ℤ) ⊗ₜ[ℤ] twoClass ≠ (0 : ℤ ⊗[ℤ] M) :=
  ⟨twiceInteger_injective, tensor_twice_zero, one_tensor_twoClass_ne_zero⟩

end StableIdealIntegralTensorMonicityLoss
