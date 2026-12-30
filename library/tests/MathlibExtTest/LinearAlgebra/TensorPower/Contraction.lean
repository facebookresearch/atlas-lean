/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorPower.Contraction

/-!
# Tests for contraction

For a free module and a linear form whose kernel is the multiples by its image
ideal, check exactness in degree two. Test the value on a pair of vectors for
an arbitrary linear form.
-/

open TensorPower PiTensorProduct

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (l : M →ₗ[R] R)

example [Module.Free R M] (h : LinearMap.ker l = LinearMap.range l • ⊤) :
    Function.Exact (contract l 2) (contract l 1) :=
  LinearMap.exact_iff.mpr ((ker_contract l 1 h).trans (range_contract l 2).symm)

example (v : Fin 2 → M) :
    contract l 1 (tprod R v) = l (v 0) • tprod R (Fin.tail v) :=
  contract_tprod l 1 v
