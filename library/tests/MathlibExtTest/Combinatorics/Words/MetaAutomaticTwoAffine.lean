/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticTwoAffine

namespace MathlibExtTest.Combinatorics.Words.MetaAutomaticTwoAffine

open MetaMathlibExt

private def pair (n : ℕ) : Bool × Bool :=
  (metaAutomaticTwo n, metaAutomaticTwo (2 * n + (metaAutomaticTwo n).toNat))

example : pair 2 = (true, true) := by
  have h := (metaAutomaticTwo_affine pair (fun _ => rfl)).1 0
  have h₀ : pair 0 = (false, false) := by decide +kernel
  rw [h₀] at h
  exact h.2.2.1

example : pair 11 = (true, true) := by
  have h := (metaAutomaticTwo_affine pair (fun _ => rfl)).1 2
  have h₂ : pair 2 = (true, true) := by decide +kernel
  rw [h₂] at h
  exact h.2.2.2

example : IsKAutomaticSequence 4 metaAutomaticTwo :=
  (metaAutomaticTwo_affine pair (fun _ => rfl)).2.1

example : ∃ δ : Fin 4 → Fin 4 → Fin 4, ∃ τ : Fin 4 → Bool,
    τ 0 = false ∧ τ (δ (δ 0 1) 0) = false := by
  obtain ⟨δ, τ, h⟩ := (metaAutomaticTwo_affine pair (fun _ => rfl)).2.2
  refine ⟨δ, τ, ?_, ?_⟩
  · simpa [Nat.digits_zero, show metaAutomaticTwo 0 = false by decide +kernel] using (h 0).symm
  · have h₄ : Nat.digits 4 4 = [0, 1] := by decide +kernel
    have hout := (h 4).symm
    rw [h₄, show metaAutomaticTwo 4 = false by decide +kernel] at hout
    exact hout

end MathlibExtTest.Combinatorics.Words.MetaAutomaticTwoAffine
