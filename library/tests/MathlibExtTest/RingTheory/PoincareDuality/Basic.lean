/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.Basic

/-! Tests for `MathlibExt.RingTheory.PoincareDuality.Basic`. -/

@[expose] public section

open MathlibExt.RingTheory.PoincareDuality

#check @hodgeRiemannForm_isSymm
#check @IsPoincareDualityAlgebra.eq_zero_of_lt
#check @IsPoincareDualityAlgebra.pow_mem
#check @IsPoincareDualityAlgebra.deg_mul_eq_zero
#check @IsPoincareDualityAlgebra.eq_zero_of_deg_mul_right
#check @IsPoincareDualityAlgebra.pairing
#check @IsPoincareDualityAlgebra.pairing_apply
#check @IsPoincareDualityAlgebra.pairing_separatingLeft
#check @IsPoincareDualityAlgebra.pairing_separatingRight
#check @IsPoincareDualityAlgebra.pairing_nondegenerate
#check @IsPoincareDualityAlgebra.finrank_eq
#check @IsPoincareDualityAlgebra.pairingEquiv
#check @IsPoincareDualityAlgebra.pairingEquiv_apply
#check @IsPoincareDualityAlgebra.decompose
#check @IsPoincareDualityAlgebra.proj
#check @IsPoincareDualityAlgebra.proj_mem
#check @IsPoincareDualityAlgebra.proj_of_mem
#check @IsPoincareDualityAlgebra.sum_proj
#check @IsPoincareDualityAlgebra.proj_sum
#check @IsPoincareDualityAlgebra.finiteDimensional_algebra
#check @IsPoincareDualityAlgebra.deg_injOn
#check @IsPoincareDualityAlgebra.finrank_top_eq_one
