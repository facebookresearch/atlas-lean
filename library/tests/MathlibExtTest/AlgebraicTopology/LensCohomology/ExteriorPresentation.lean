/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.LensCohomology.ExteriorPresentation
import Mathlib.Tactic.Ring

open AlgebraicTopology.LensInvariants Polynomial TrivSqZeroExt
open scoped TensorProduct

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ZMod 7

-- For an order-three subgroup the degree-five exterior generator and two copies of the
-- degree-six polynomial generator multiply to the degree-seventeen class αβ⁸.
example (H : Subgroup Kˣ) (h : Nat.card H = 3) :
    (exteriorFixed H ((ExteriorAlgebra.ι K (1 : K) ⊗ₜ[K] (1 : K[X])) *
      (1 ⊗ₜ[K] (X : K[X])) ^ 2)).val = inr (X ^ 8) := by
  rw [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
    exteriorFixed_odd, exteriorFixed_even, h]
  apply TrivSqZeroExt.ext <;> simp [pow_two, mul_assoc, ← pow_add]
  ring

-- The isomorphism reads both coordinates of a non-homogeneous tensor without dropping
-- the exterior summand when its polynomial coefficient has a nonzero constant.
example (P Q : K[X]) : exteriorCoordinates K
    ((1 ⊗ₜ[K] P) + (ExteriorAlgebra.ι K (1 : K) ⊗ₜ[K] (Q + 1))) = inl P + inr (Q + 1) := by
  rw [map_add, exteriorCoordinates_polynomial, exteriorCoordinates_odd]

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

-- An order-four subgroup over F₁₃ gives classes of degrees seven and eight.
example : ∃ H : Subgroup (ZMod 13)ˣ, Nat.card H = 4 ∧
    ∃ e : ExteriorAlgebra (ZMod 13) (ZMod 13) ⊗[ZMod 13] (ZMod 13)[X] ≃ₐ[ZMod 13] fixed H,
      (e (1 ⊗ₜ[ZMod 13] (X : (ZMod 13)[X]))).val = inl (X ^ 4) ∧
      (e (ExteriorAlgebra.ι (ZMod 13) 1 ⊗ₜ[ZMod 13] (1 : (ZMod 13)[X]))).val = inr (X ^ 3) :=
  primeField_presentation 13 4 (by decide)
