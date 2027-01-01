/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.SignCoefficients
import MathlibExt.NumberTheory.BoundedTernary.SignProduct

open MathlibExt.NumberTheory.BoundedTernary

-- An odd valuation at an inert prime forces the coefficient to vanish.
example (ψ : SignCharacter) (h : ψ.value 2 = -1) : ψ.coeff 8 = 0 := by
  by_contra he
  apply ψ.ne_neg_one (by decide) he Nat.prime_two _ h
  rw [show 8 = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same]
  exact ⟨1, rfl⟩

example (ψ φ : SignCharacter) (hp : ψ.χ.IsPrimitive) (hp' : φ.χ.IsPrimitive)
    (hne : ψ ≠ φ) :
    ∃ θ : SignCharacter, 0 ≤ (ψ.coeff * φ.seq * θ.seq) 12 := by
  obtain ⟨θ, _, h⟩ := ψ.exists_product φ hp hp' hne
  exact ⟨θ, ψ.four_nonneg φ θ h 12⟩
