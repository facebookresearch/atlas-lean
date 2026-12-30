/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Flat.ExactOfFibers
import Mathlib.Tactic

/-!
# Tests for the exactness of complexes of flat modules from their fibres

An isomorphism stays exact with every coefficient module. Multiplication by `2` on `ℤ` is injective
but not on the fibre at `2`, so exactness over the base ring alone does not suffice.
-/

open TensorProduct

namespace MathlibExtTest.RingTheory.Flat.ExactOfFibers

example (J : Type) [AddCommGroup J] [Module ℤ J] :
    Function.Injective ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).lTensor J) :=
  (Module.Flat.exact_lTensor_of_forall_residueField (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
    (0 : ℤ →ₗ[ℤ] PUnit) (0 : PUnit →ₗ[ℤ] PUnit) (by simp) (by simp) (fun p ↦
      ⟨p.asIdeal.ResidueField, inferInstance, inferInstance, inferInstance, inferInstance, by
        refine ⟨by simpa using Function.injective_id, fun x ↦ ?_, fun x ↦ ?_⟩
        · simp
        · exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩) J).1

example : Function.Injective (LinearMap.lsmul ℤ ℤ 2) ∧
    ¬ Function.Injective ((LinearMap.lsmul ℤ ℤ 2).lTensor (ZMod 2)) := by
  refine ⟨fun a b h ↦ by simpa using h, fun h ↦ ?_⟩
  have h1 : (LinearMap.lsmul ℤ ℤ 2).lTensor (ZMod 2) ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) =
      (LinearMap.lsmul ℤ ℤ 2).lTensor (ZMod 2) 0 := by
    rw [LinearMap.lTensor_tmul, LinearMap.lsmul_apply, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', map_zero, show (2 : ℤ) • (1 : ZMod 2) = 0 from by decide,
      TensorProduct.zero_tmul]
  have h2 := congrArg (TensorProduct.rid ℤ (ZMod 2)) (h h1)
  simp at h2

end MathlibExtTest.RingTheory.Flat.ExactOfFibers
