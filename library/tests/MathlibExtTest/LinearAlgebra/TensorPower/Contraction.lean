/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorPower.Contraction
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Tests for contraction

For a free module and a linear form whose kernel is the multiples by its image
ideal, check exactness in degree two. Test the value on a pair of vectors for
an arbitrary linear form. State the image of an ideal multiple after tensoring
for the adic completion of the ring and for a quotient of the ring.
-/

open TensorPower PiTensorProduct
open scoped TensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (l : M →ₗ[R] R)

example [Module.Free R M] (h : LinearMap.ker l = LinearMap.range l • ⊤) :
    Function.Exact (contract l 2) (contract l 1) :=
  LinearMap.exact_iff.mpr ((ker_contract l 1 h).trans (range_contract l 2).symm)

example (v : Fin 2 → M) :
    contract l 1 (tprod R v) = l (v 0) • tprod R (Fin.tail v) :=
  contract_tprod l 1 v

/- Tensoring with the completion of the ring with respect to another ideal. -/
example (I J : Ideal R) :
    LinearMap.range (TensorProduct.map (LinearMap.id : AdicCompletion I R →ₗ[R] _)
      (J • (⊤ : Submodule R M)).subtype) =
      J • (⊤ : Submodule R (AdicCompletion I R ⊗[R] M)) :=
  Submodule.range_lTensor_smul_top J

/- Over the quotient by the same ideal, the inclusion of the ideal multiple becomes zero. -/
example (J : Ideal R) : (J • (⊤ : Submodule R M)).subtype.lTensor (R ⧸ J) = 0 := by
  rw [← LinearMap.range_eq_bot, Submodule.range_lTensor_smul_top, eq_bot_iff, Submodule.smul_le]
  intro r hr z _
  induction z using TensorProduct.inductionOn with
  | tmul x m =>
    rw [TensorProduct.smul_tmul', Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul, TensorProduct.zero_tmul]
    exact Submodule.zero_mem _
  | add _ _ hx hy => rw [smul_add]; exact add_mem (hx trivial) (hy trivial)
