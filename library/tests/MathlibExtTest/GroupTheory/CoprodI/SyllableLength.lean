/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CoprodI.SyllableLength
import Mathlib.Data.ZMod.Defs

/-! # Tests for syllable length in a free product -/

open Monoid Monoid.CoprodI

section Definition

variable {m : ℕ} {F : Fin m → Type*} [∀ i, Group (F i)] [∀ i, DecidableEq (F i)]

-- The product of a reduced word has the length of that word.
private theorem length_prod (w : Word F) : syllableLength w.prod = w.toList.length :=
  congrArg (fun v : Word F => v.toList.length) (Word.equiv.apply_symm_apply w)

-- Writing `g = g₁ ⋯ g_ℓ` with nonidentity syllables from different successive factors determines
-- `ℓ`, and `ℓ` is the syllable length of `g`.
example (g : CoprodI F) (ℓ : ℕ) :
    syllableLength g = ℓ ↔ ∃ l : List (Σ i, F i), (∀ s ∈ l, s.2 ≠ 1) ∧
      l.IsChain (fun s t => s.1 ≠ t.1) ∧ (l.map fun s => of s.2).prod = g ∧ l.length = ℓ := by
  constructor
  · rintro rfl
    exact ⟨(Word.equiv g).toList, (Word.equiv g).ne_one, (Word.equiv g).chain_ne,
      Word.equiv.symm_apply_apply g, rfl⟩
  · rintro ⟨l, hne, hchain, rfl, rfl⟩
    exact length_prod ⟨l, hne, hchain⟩

-- The identity has length zero, and no other element has.
private theorem length_eq_zero_iff {g : CoprodI F} : syllableLength g = 0 ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ length_prod Word.empty⟩
  have hw : Word.equiv g = Word.empty := Word.ext (List.eq_nil_of_length_eq_zero h)
  exact (Word.equiv.symm_apply_apply g).symm.trans (congrArg Word.prod hw)

-- An element of a factor other than the identity has length one.
example {i : Fin m} {x : F i} (hx : x ≠ 1) : syllableLength (of x) = 1 := by
  rw [← NeWord.prod_singleton x hx]
  exact length_prod _

-- The length does not depend on how equality in the factors is decided.
example (d : ∀ i, DecidableEq (F i)) (g : CoprodI F) :
    @syllableLength m F _ d g = syllableLength g := by
  congr!

end Definition

section Values

-- The free product of cyclic groups of orders two and three.
private abbrev C (i : Fin 2) : Type := Multiplicative (ZMod (i.val + 2))

private def a : CoprodI C := of (i := 0) (Multiplicative.ofAdd 1)
private def b : CoprodI C := of (i := 1) (Multiplicative.ofAdd 1)

-- An alternating product of nonidentity elements is reduced.
example : syllableLength (a * b * a * b) = 4 := by decide

-- Neighbors from one factor count as one syllable, or as none if their product is the identity.
example : syllableLength (b * b) = 1 := by decide
example : syllableLength (b * b * b) = 0 := by decide
example : syllableLength ((a * b) * (b * a)) = 3 := by decide
example : syllableLength ((a * b) * (b * b * a)) = 0 := by decide

end Values

section EdgeCases

-- With trivial factors only, in particular with no factor, every element has length zero.
example {m : ℕ} {F : Fin m → Type*} [∀ i, Group (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, Subsingleton (F i)] (g : CoprodI F) : syllableLength g = 0 := by
  refine length_eq_zero_iff.mpr (g.induction_on rfl (fun i x => ?_) ?_)
  · rw [Subsingleton.elim x 1, map_one]
  · rintro x y rfl rfl
    exact mul_one 1

-- With one factor there is at most one syllable.
example {F : Fin 1 → Type*} [∀ i, Group (F i)] [∀ i, DecidableEq (F i)] (g : CoprodI F) :
    syllableLength g ≤ 1 := by
  rcases h : (Word.equiv g).toList with _ | ⟨s, _ | ⟨t, l⟩⟩
  · simp [syllableLength, h]
  · simp [syllableLength, h]
  · have hc := (Word.equiv g).chain_ne
    rw [h] at hc
    exact absurd (Subsingleton.elim s.1 t.1) (List.isChain_cons_cons.mp hc).1

end EdgeCases
