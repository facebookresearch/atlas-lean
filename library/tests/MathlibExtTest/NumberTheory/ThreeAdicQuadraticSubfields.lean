/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeAdicQuadraticSubfields

#print axioms MathlibExt.NumberTheory.three_adic_quadratic_subfields_and_their_ramification

open IntermediateField
open scoped IntermediateField

example {Ω : Type} [Field Ω] [Algebra ℚ_[3] Ω] [Algebra ℤ_[3] Ω] [IsScalarTower ℤ_[3] ℚ_[3] Ω]
    (r s t ζ : Ω) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) (ht : t ^ 2 = 6)
    (hζ : IsPrimitiveRoot ζ 8) : ℚ_[3]⟮s⟯ ≠ ℚ_[3]⟮t⟯ ∧ ℚ_[3]⟮ζ⟯ = ℚ_[3]⟮r⟯ := by
  have H := MathlibExt.NumberTheory.three_adic_quadratic_subfields_and_their_ramification
    r s t ζ hr hs ht hζ
  exact ⟨H.2.2.1,H.2.2.2.1⟩
