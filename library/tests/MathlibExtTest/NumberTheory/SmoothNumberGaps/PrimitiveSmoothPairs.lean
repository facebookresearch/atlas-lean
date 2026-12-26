/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.PrimitiveSmoothPairs

open MathlibExt.NumberTheory.SmoothNumberGaps

-- The exclusion concerns both terms, including the case of a gap equal to the bound.
example (S : Finset ℕ) (hS : 2 ∉ S) (B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ x : ℕ, 0 < x → x < x + B → x.Coprime (x + B) →
      x.primeFactors ⊆ insert p S → (x + B).primeFactors ⊆ insert p S →
      x.primeFactors ⊆ S ∧ (x + B).primeFactors ⊆ S := by
  obtain ⟨p, hp, hp', he⟩ := extend_support S hS B
  exact ⟨p, by omega, hp', fun x hx hxy => he x _ hx hxy le_rfl⟩
