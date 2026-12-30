/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProductTheoremSpecialLinear

/-!
# A single exponent for all fields in dimension two
-/

open scoped Pointwise

example :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (k : Type*) [Field k] [Fintype k] [DecidableEq k]
        (A : Finset (Matrix.SpecialLinearGroup (Fin 2) k)),
        A⁻¹ = A → 1 ∈ A →
        Subgroup.closure (A : Set (Matrix.SpecialLinearGroup (Fin 2) k)) = ⊤ →
        (A.card : ℝ) ^ (1 + δ) ≤ (A ^ 3).card ∨
          (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) k) : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤ A.card :=
  MetaMathlibExt.product_theorem_special_linear (n := 2) (1 / 2) (by norm_num) (by norm_num)
