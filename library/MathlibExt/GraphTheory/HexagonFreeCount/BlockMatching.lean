/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Powerset
import MathlibExt.Combinatorics.Enumerative.PartialMatchingCount

/-!
# Partial matchings between labelled blocks

A finite domain and an injection from that domain specify exactly which ordered pairs are matched.
-/

@[expose] public section
open Finset

namespace MathlibExt.GraphTheory.HexagonFreeCount.BlockMatching

/-- **Partial matching between two labelled blocks.** A subset of the first block and an injection
from it into the second specify a matching between blocks of size $k$. -/
abbrev Code (k : ℕ) := Σ s : Finset (Fin k), ↥s ↪ Fin k

/-- **Matched labels.** Labels $i,j$ are matched if $i$ belongs to the chosen domain and its image
under the chosen injection is $j$. -/
def Rel {k : ℕ} (c : Code k) (i j : Fin k) : Prop := ∃ hi : i ∈ c.1, c.2 ⟨i, hi⟩ = j

/-- **Unique right partner.** If a partial matching matches the same left label to two right
labels, the two right labels coincide. -/
theorem right_unique {k : ℕ} {c : Code k} {i j₁ j₂ : Fin k}
    (h₁ : Rel c i j₁) (h₂ : Rel c i j₂) : j₁ = j₂ := by
  obtain ⟨_, rfl⟩ := h₁
  obtain ⟨_, rfl⟩ := h₂
  rfl

/-- **Unique left partner.** If a partial matching matches two left labels to the same right
label, the two left labels coincide. -/
theorem left_unique {k : ℕ} {c : Code k} {i₁ i₂ j : Fin k}
    (h₁ : Rel c i₁ j) (h₂ : Rel c i₂ j) : i₁ = i₂ := by
  obtain ⟨_, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  exact congrArg Subtype.val (c.2.injective (h₁.trans h₂.symm))

/-- **A matching is determined by its pairs.** Two partial matchings between the same labelled
blocks are equal if they match exactly the same pairs of labels. -/
theorem rel_ext {k : ℕ} {c d : Code k} (h : ∀ i j, Rel c i j ↔ Rel d i j) : c = d := by
  obtain ⟨s, f⟩ := c
  obtain ⟨t, g⟩ := d
  have st : s = t := by
    ext i
    constructor
    · intro hi
      exact ((h i (f ⟨i, hi⟩)).mp ⟨hi, rfl⟩).choose
    · intro hi
      exact ((h i (g ⟨i, hi⟩)).mpr ⟨hi, rfl⟩).choose
  subst t
  suffices f = g by cases this; rfl
  apply Function.Embedding.ext
  intro ⟨i, hi⟩
  exact ((h i (g ⟨i, hi⟩)).mpr ⟨hi, rfl⟩).choose_spec

/-- **Counting block matchings.** For two blocks of size $k$, the number of partial matchings is
the sum over $0\le j\le k$ of $\binom{k}{j}$ times the falling factorial of $k$ of length $j$. -/
theorem count (k : ℕ) : Fintype.card (Code k) =
    ∑ j ∈ range (k + 1), k.choose j * k.descFactorial j := by
  let e : Code k ≃ (Fin k ≃. Fin k) :=
    (Equiv.sigmaCongrRight fun s : Finset (Fin k) =>
      (Combinatorics.PartialMatchingCount.fiberEquiv (β := Fin k) s).symm).trans
        (Equiv.sigmaFiberEquiv Combinatorics.PartialMatchingCount.dom)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
  simpa only [Fintype.card_fin] using
    Combinatorics.PartialMatchingCount.natCard_pequiv (α := Fin k) (β := Fin k)

/-- **Partial matchings on two blocks of sixteen.** There are exactly 6,199,668,952,527,617
distinct partial matchings between two labelled blocks of size sixteen. -/
theorem count_sixteen : Fintype.card (Code 16) = 6199668952527617 := by
  rw [count]
  decide +kernel

end MathlibExt.GraphTheory.HexagonFreeCount.BlockMatching
