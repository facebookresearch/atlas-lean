/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.AvoidingPrime

open MathlibExt.NumberTheory.SmoothNumberGaps

-- Check the selected prime and both residue conditions in the very same field.
example (B : ℕ) :
    ∃ p > B, p.Prime ∧ ∃ (F : Type) (_ : Field F), (p : F) = 0 ∧
      ∃ n : ℕ, Odd n ∧ (∀ y : F, y ^ n ≠ 2) ∧ ∃ x : F, x ^ n = 3 := by
  obtain ⟨p, hB, hp, F, _, hz, h⟩ := avoiding_prime (fun _ : Unit => 2) (by decide) {3} B
  obtain ⟨n, hn, h₂, h₃⟩ := h ()
  exact ⟨p, hB, hp, F, inferInstance, hz, n, hn, by simpa using h₂,
    by simpa using h₃ 3 (by simp) (by decide)⟩
