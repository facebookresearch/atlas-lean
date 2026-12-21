/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageGeneration
import Mathlib.Data.Set.Finite.Lemmas

/-! Tests for set-driven generation, repetition, and the order of the quantifiers. -/

namespace Cslib.LanguageGeneration.Tests

-- Li–Han–Jiang–Gao, Proposition 7.2 (preprint, https://arxiv.org/pdf/2609.10525v1#page=13),
-- use precisely the complement of the proposed fresh string for the cofinite family.
-- A countably infinite family where there is no fresh universally safe answer at *any*
-- particular finite sample: for each proposed fresh answer, some consistent target omits it.
private def family : Set (Set ℕ) := Set.range fun n : ℕ => ({n} : Set ℕ)ᶜ

example : ∃ G : Finset ℕ → ℕ, ∀ K ∈ family, ∃ A : Finset ℕ, (↑A : Set ℕ) ⊆ K ∧
    ∀ S : Finset ℕ, A ⊆ S → (↑S : Set ℕ) ⊆ K → G S ∈ K ∧ G S ∉ S := by
  apply exists_finite_witness_generator
  · exact Set.countable_range _
  · rintro _ ⟨n, rfl⟩; exact (Set.finite_singleton n).infinite_compl

example (S : Finset ℕ) (x : ℕ) :
    ¬ (x ∉ S ∧ ∀ K ∈ family, (↑S : Set ℕ) ⊆ K → x ∈ K) := by
  rintro ⟨fresh, safe⟩
  have excluded := safe ({x}ᶜ : Set ℕ) ⟨x, rfl⟩ (by
    intro y hy eq; exact fresh (Set.mem_singleton_iff.mp eq ▸ hy))
  exact excluded rfl

-- The same observed string can appear twice. Already at time one there is no new string
-- in this singleton target; this is why the positive theorem requires infinite languages.
example {U : Set String} (x : U) : ¬∃ g, GeneratesFrom g {x} := by
  rintro ⟨g, h⟩
  have enum : Enumerates {x} (fun _ => x) := by
    exact ⟨fun _ => rfl, fun y hy => ⟨0, (Set.mem_singleton_iff.mp hy).symm⟩⟩
  obtain ⟨T, works⟩ := h _ enum
  obtain ⟨mem, fresh⟩ := works (T + 2) (by omega)
  rw [Set.mem_singleton_iff.mp mem] at fresh
  exact fresh ((mem_observationPrefix _ _).mpr ⟨0, by omega, rfl⟩)

-- A nonempty universe and an empty family are harmless: use any constant output.
-- In an empty universe there cannot even be an output for the empty history.
example {U : Set String} (x : U) : ∃ g : List U → U, ∀ K ∈ (∅ : Set (Set U)), GeneratesFrom g K :=
  ⟨fun _ => x, by simp⟩

example : ¬ ∃ g : List (∅ : Set String) → (∅ : Set String),
    ∀ K ∈ (∅ : Set (Set (∅ : Set String))), GeneratesFrom g K := by
  rintro ⟨g, _⟩; exact (g []).property

-- Exercise the actual specification in the vacuous-family case: its third component
-- is true on a nonempty universe, even though no membership query can ever be made.
example (U : Set String) (x : U) (hU : U.Countable) :
    (generationInTheLimit U ∅ hU Set.countable_empty (by simp)
      (fun _ _ => false) (by simp)).val.2.2 := by
  apply (generationInTheLimit U ∅ hU Set.countable_empty (by simp)
    (fun _ _ => false) (by simp)).property.2.2.mpr
  exact ⟨fun _ => x, by simp⟩

end Cslib.LanguageGeneration.Tests
