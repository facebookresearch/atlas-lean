/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finsupp.Lex
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsUniqueZeckendorfCollection

/-!
# Tests for prescribed Zeckendorf predecessors
-/

open MetaMathlibExt

private noncomputable def doubles (m : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single (m - 1) 2

private theorem doubles_spec (m : ℕ) (hm : 1 ≤ m) :
    doubles m (m - 1) ≠ 0 ∧ ∀ j, m ≤ j → doubles m j = 0 := by
  refine ⟨by simp [doubles], fun j hj => ?_⟩
  simp [doubles, show m - 1 ≠ j by omega]

-- The digit 2 at position zero carries directly to the next basis digit.
example : ∃ E : Set (ℕ →₀ ℕ), 0 ∈ E ∧ Finsupp.single 0 2 ∈ E ∧
    IsImmediateSuccessor E (Finsupp.single 0 2) (Finsupp.single 1 1) := by
  obtain ⟨E, ⟨hE, hp⟩, _⟩ := existsUnique_zeckendorfCollection doubles doubles_spec
  have h : IsImmediatePredecessor E (Finsupp.single 1 1) (Finsupp.single 0 2) :=
    hp 1 le_rfl
  refine ⟨E, hE.1, h.1, hE.2.1 1, h.2.1, fun x hx hlt => ?_⟩
  rcases lt_trichotomy (toColex x) (toColex (Finsupp.single 1 1 : ℕ →₀ ℕ)) with h' | h' | h'
  · have order (a b : ℕ →₀ ℕ) : AscLexLT a b ↔ toColex a < toColex b := by
      simp only [AscLexLT, Finsupp.Colex.lt_iff, ofColex_toColex, and_comm]
    rcases h.2.2 x hx ((order _ _).mpr h') with rfl | hx'
    · exact (lt_irrefl _ ((order _ _).mp hlt)).elim
    · exact (lt_asymm ((order _ _).mp hlt) ((order _ _).mp hx')).elim
  · exact Or.inl (toColex.injective h')
  · right
    simpa only [AscLexLT, Finsupp.Colex.lt_iff, ofColex_toColex, and_comm] using h'

-- The value assigned to the unused zeroth predecessor cannot change the collection.
example {E F : Set (ℕ →₀ ℕ)} (hE : IsZeckendorfCollection E) (hF : IsZeckendorfCollection F)
    (he : ∀ m, 1 ≤ m → IsImmediatePredecessor E (Finsupp.single m 1) (doubles m))
    (hf : ∀ m, 1 ≤ m → IsImmediatePredecessor F (Finsupp.single m 1)
      (if m = 0 then 0 else doubles m)) : E = F := by
  apply (existsUnique_zeckendorfCollection doubles doubles_spec).unique ⟨hE, he⟩
  exact ⟨hF, fun m hm => by simpa [show m ≠ 0 by omega] using hf m hm⟩
