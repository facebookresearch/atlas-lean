/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.Orientations

open NumberField NumberField.RadicalTower Module

-- At equality in the norm bound there are no repeated orientations.
example {K : Type} [Field K] [NumberField K] (c : 𝓞 K ≃+* 𝓞 K) (hc : Function.Involutive c)
    (S : Finset (Ideal (𝓞 K))) (hs : ∀ P ∈ S, P.IsMaximal ∧ 2 ≤ P.absNorm ∧ Ideal.comap c P ∉ S)
    (M : ℕ) (he : (∏ P ∈ S, P * Ideal.comap c P) = Ideal.span {(M : 𝓞 K)})
    (h : ∀ A : Ideal (𝓞 K), A.absNorm ^ 2 = M ^ finrank ℚ K →
      ∃ x ∈ A, x ≠ 0 ∧ (Algebra.norm ℤ x).natAbs = A.absNorm) :
    ∃ W : Finset (𝓞 K), 2 ^ S.card ≤ W.card ∧ ∀ x ∈ W, (M : 𝓞 K) ∣ x * c x := by
  obtain ⟨W, hw, hx⟩ := oriented_elements c hc hs (C := 1) he (fun _ ↦ True) (by
    intro A ha
    obtain ⟨x, hmem, hne, heq⟩ := h A ha
    exact ⟨x, hmem, hne, trivial, by rw [heq, one_mul]⟩)
  exact ⟨W, by simpa using hw, fun x hmem ↦ (hx x hmem).2.2⟩

#print axioms NumberField.RadicalTower.oriented_elements
