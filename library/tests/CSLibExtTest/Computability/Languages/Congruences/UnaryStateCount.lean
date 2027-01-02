/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.Congruences.UnaryStateCount

open Cslib.Decidability (unaryLang)
open Cslib.Language (isLeast_unaryLang_stateCount)

-- The empty language has threshold zero and period one.
example : IsLeast {m : ℕ | ∃ M : DFA Unit (Fin m), M.accepts = unaryLang ∅} 1 := by
  apply isLeast_unaryLang_stateCount (b := 0) (p := 1)
  · exact ⟨⟨1, by decide, fun _ _ ↦ Iff.rfl⟩, fun _ _ ↦ Nat.zero_le _⟩
  · exact ⟨⟨by decide, fun _ _ ↦ Iff.rfl⟩, fun _ hd ↦ hd.1⟩

-- Positive even lengths: the empty word does not belong to the even phase of the cycle.
example : IsLeast {m : ℕ | ∃ M : DFA Unit (Fin m),
    M.accepts = unaryLang {n | 0 < n ∧ n % 2 = 0}} 3 := by
  have hper : ∀ n ≥ 1, (0 < n ∧ n % 2 = 0) ↔ (0 < n + 2 ∧ (n + 2) % 2 = 0) := by
    intro n hn
    omega
  apply isLeast_unaryLang_stateCount (b := 1) (p := 2)
  · refine ⟨⟨2, by decide, hper⟩, ?_⟩
    rintro i ⟨d, hd, h⟩
    by_contra! hi
    have h₀ := h 0 (by omega)
    have h₁ := h d (by omega)
    simp only [Set.mem_ofPred_eq] at h₀ h₁
    omega
  · refine ⟨⟨by decide, hper⟩, ?_⟩
    rintro d ⟨hd, h⟩
    have h₂ := (h 2 (by decide)).mp ⟨by decide, by decide⟩
    have heven : (2 + d) % 2 = 0 := h₂.2
    omega
