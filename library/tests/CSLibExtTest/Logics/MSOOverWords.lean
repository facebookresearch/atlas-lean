/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.MSOOverWords

/-! # Tests for monadic second-order logic over words -/

namespace Cslib.Logic.MSOOverWordsWanted.Tests

open Cslib.Logic.MonadicOrder

-- Falsity defines the empty language: no word satisfies it, the empty word included.
example : (msoOverWords (A := Bool)).language .bot = 0 := by
  ext w
  rw [MSOOverWordsData.mem_language]
  cases w <;> exact iff_of_false id (Language.notMem_zero _)

-- The tautology `⊥ → ⊥` holds in every word model, so its language contains every word,
-- the empty word included.
example (w : List Bool) : w ∈ (msoOverWords (A := Bool)).language (.imp .bot .bot) := by
  rw [MSOOverWordsData.mem_language]
  cases w <;> exact id

/-- Some position carries the letter `true`: `∃ x, P_true(x)`. -/
private def someTrue : Sentence Bool := .ex (.pred true 0)

/-- Every position carries the letter `true`: `∀ x, P_true(x)`. -/
private def allTrue : Sentence Bool := .all (.pred true 0)

-- The letter predicates read the word: `P_true` holds at the second position of `false true`.
example : [false, true] ∈ (msoOverWords (A := Bool)).language someTrue := by
  rw [MSOOverWordsData.mem_language]
  exact (Formula.realize_ex ..).2 ⟨(1 : Fin 2), rfl⟩

example : [false, false] ∉ (msoOverWords (A := Bool)).language someTrue := by
  rw [MSOOverWordsData.mem_language]
  intro h
  obtain ⟨i, hi⟩ := (Formula.realize_ex ..).1 h
  have key : ∀ j : Fin 2, [false, false].get j ≠ true := by decide
  exact key i hi

-- The empty word satisfies no existential sentence and every universal one.
example : [] ∉ (msoOverWords (A := Bool)).language someTrue := by
  rw [MSOOverWordsData.mem_language]
  exact fun h => h fun a => a.elim

example : [] ∈ (msoOverWords (A := Bool)).language allTrue := by
  rw [MSOOverWordsData.mem_language]
  exact fun a => a.elim

example : [true, false] ∉ (msoOverWords (A := Bool)).language allTrue := by
  rw [MSOOverWordsData.mem_language]
  intro h
  exact Bool.false_ne_true (h (1 : Fin 2))

/-- A position carrying `false` comes before one carrying `true`:
`∃ x, ∃ y, x < y ∧ P_false(x) ∧ P_true(y)`, written with implication and falsity. The bound
variable numbered `1` is the outer one, `x`. -/
private def falseThenTrue : Sentence Bool :=
  .ex (.ex (Formula.neg (.imp (.lt 1 0) (.imp (.pred false 1) (Formula.neg (.pred true 0))))))

-- The order of positions matters: `false true` has the pattern, `true false` does not.
example : [false, true] ∈ (msoOverWords (A := Bool)).language falseThenTrue := by
  rw [MSOOverWordsData.mem_language]
  refine (Formula.realize_ex ..).2 ⟨(0 : Fin 2), (Formula.realize_ex ..).2 ⟨(1 : Fin 2), ?_⟩⟩
  exact fun h => h (show (0 : Fin 2) < 1 by decide) rfl rfl

example : [true, false] ∉ (msoOverWords (A := Bool)).language falseThenTrue := by
  rw [MSOOverWordsData.mem_language]
  intro h
  obtain ⟨x, hx⟩ := (Formula.realize_ex ..).1 h
  obtain ⟨y, hy⟩ := (Formula.realize_ex ..).1 hx
  have key : ∀ i j : Fin 2,
      i < j → [true, false].get i = false → [true, false].get j ≠ true := by decide
  exact hy (key x y)

/-- Some set of positions contains every position. -/
private def coversAll : Sentence Empty := .exSet (.all (.mem 0 0))

-- S1S and WS1S differ: only an arbitrary set can cover the infinite order `(ℕ, <)`.
example : coversAll ∈ (msoOverWords (A := Bool)).s1s := by
  rw [MSOOverWordsData.s1s_eq]
  exact (Formula.realize_exSet ..).2 ⟨Set.univ, trivial, fun x => Set.mem_univ x⟩

example : coversAll ∉ (msoOverWords (A := Bool)).ws1s := by
  rw [MSOOverWordsData.ws1s_eq]
  intro h
  obtain ⟨s, hs, cover⟩ := (Formula.realize_exSet ..).1 h
  have hall : s = Set.univ := Set.eq_univ_iff_forall.mpr cover
  exact Set.infinite_univ (hall ▸ hs)

end Cslib.Logic.MSOOverWordsWanted.Tests
