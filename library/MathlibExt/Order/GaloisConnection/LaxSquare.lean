/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.GaloisConnection.Defs

/-!
# Lax squares of Galois connections

Let `f ⊣ fr` and `p₁ ⊣ p₁r` be Galois connections, and `p₀`, `g` monotone with `f ∘ p₀ ≤ g ∘ p₁`. Then
`f a ≤ g b ↔ ∃ w, a ≤ p₀ w ∧ p₁ w ≤ b` holds for all `a`, `b` if and only if `p₀ ∘ p₁r = fr ∘ g`.

## Main declarations

* `GaloisConnection.le_iff_exists_iff_comp_eq`
-/

@[expose] public section

namespace GaloisConnection

/-- For Galois connections `f ⊣ fr` and `p₁ ⊣ p₁r`, with `p₀` and `g` monotone, and a lax square `f ∘ p₀ ≤ g ∘ p₁`, the comma
condition `f a ≤ g b ↔ ∃ w, a ≤ p₀ w ∧ p₁ w ≤ b` is equivalent to `p₀ ∘ p₁r = fr ∘ g`. -/
theorem le_iff_exists_iff_comp_eq {α β γ δ : Type*} [PartialOrder α] [PartialOrder β]
    [PartialOrder γ] [PartialOrder δ]
    (p₀ : δ → α) (p₁ : δ → β) (f : α → γ) (g : β → γ)
    (fr : γ → α) (p₁r : β → δ)
    (hp₀ : Monotone p₀) (hg : Monotone g)
    (hf : GaloisConnection f fr) (hp₁ : GaloisConnection p₁ p₁r)
    (hlax : ∀ w, f (p₀ w) ≤ g (p₁ w)) :
    (∀ a b, f a ≤ g b ↔ ∃ w, a ≤ p₀ w ∧ p₁ w ≤ b) ↔
    (∀ b, p₀ (p₁r b) = fr (g b)) := by
  constructor
  · intro hexact b
    apply le_antisymm
    · exact (hf _ _).mp (le_trans (hlax (p₁r b)) (hg (hp₁.l_u_le b)))
    · obtain ⟨w, hw1, hw2⟩ := (hexact (fr (g b)) b).mp (hf.l_u_le (g b))
      exact le_trans hw1 (hp₀ ((hp₁ _ _).mp hw2))
  · intro hbc a b
    constructor
    · intro hab
      refine ⟨p₁r b, ?_, hp₁.l_u_le b⟩
      rw [hbc b]
      exact (hf _ _).mp hab
    · intro ⟨w, h1, h2⟩
      exact le_trans (le_trans (hf.monotone_l h1) (hlax w)) (hg h2)

end GaloisConnection
