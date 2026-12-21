/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CoprimeAutomorphismCentralizer

/-!
# A moved element outside the fixed centralizer

The refutation supplies an automorphism that moves an element, and that element cannot
commute with the distinguished prime-order element.
-/

open MathlibExt.GroupTheory.CoprimeAutomorphismCentralizerKourovka4Problem23Wanted

example : ∃ (G : Type) (_ : Group G) (_ : Finite G) (τ x : G) (α : MulAut G),
    IsSimpleGroup G ∧ (orderOf τ).Prime ∧ Nat.Coprime (orderOf α) (Nat.card G) ∧
    (∀ g : G, g * τ = τ * g → α g = g) ∧ α x ≠ x ∧ x * τ ≠ τ * x := by
  classical
  by_contra h
  apply coprimeAutomorphismCentralizingCentralizerTrivial_refuted
  intro G _ _ τ α hs hp hc hfix
  apply MulEquiv.ext
  intro x
  by_contra hx
  exact h ⟨G, inferInstance, inferInstance, τ, x, α, hs, hp, hc, hfix, hx,
    fun hcomm => hx (hfix x hcomm)⟩
