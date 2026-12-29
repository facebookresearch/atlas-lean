/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.SignProduct

open MathlibExt.NumberTheory.BoundedTernary

-- At a common negative value the product has value one.
example (ψ φ : SignCharacter) (hp : ψ.χ.IsPrimitive) (hp' : φ.χ.IsPrimitive)
    (hne : ψ ≠ φ) (h : ψ.value 2 = -1) (h' : φ.value 2 = -1) :
    ∃ θ : SignCharacter, θ.q = ψ.q * φ.q ∧ θ.value 2 = 1 := by
  obtain ⟨θ, hq, he⟩ := ψ.exists_product φ hp hp' hne
  exact ⟨θ, hq, by simp [he, h, h']⟩
