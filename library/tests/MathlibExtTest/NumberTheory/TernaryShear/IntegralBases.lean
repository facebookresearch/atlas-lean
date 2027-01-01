/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.IntegralBases

/-! # A basis change followed by its inverse -/

open Matrix MathlibExt.NumberTheory.TernaryShear

example (γ : Change) (n : IVec) :
    basis γ⁻¹ *ᵥ embed (γ.val *ᵥ n) =
      embed n := by
  rw [embed_mul, mulVec_mulVec]
  change (basis γ⁻¹ * basis γ) *ᵥ _ = _
  rw [basis_inv_mul, one_mulVec]
