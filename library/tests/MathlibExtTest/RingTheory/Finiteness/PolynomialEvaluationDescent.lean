/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.RingTheory.Finiteness.PolynomialEvaluationDescent

open Module Polynomial

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

-- An annihilating polynomial upstairs also annihilates the induced endomorphism downstairs.
example {n : ℕ} (m : Fin n → M) (hsurj : Function.Surjective (piEquiv (Fin n) R M m))
    {φ : End R M} {Φ : End R (Fin n → R)}
    (h : φ ∘ₗ piEquiv (Fin n) R M m = piEquiv (Fin n) R M m ∘ₗ Φ)
    (p : R[X]) (hp : aeval Φ p = 0) : aeval φ p = 0 := by
  have heq := aeval_comp_piEquiv m hsurj h p
  rw [hp, LinearMap.comp_zero] at heq
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  exact LinearMap.congr_fun heq x

-- The empty family covers the zero module.
example (p : R[X]) (φ Φ : End R (Fin 0 → R)) :
    let α := piEquiv (Fin 0) R (Fin 0 → R) 0
    aeval φ p ∘ₗ α = α ∘ₗ aeval Φ p := by
  apply aeval_comp_piEquiv
  · exact fun y ↦ ⟨0, Subsingleton.elim _ y⟩
  · exact Subsingleton.elim _ _
