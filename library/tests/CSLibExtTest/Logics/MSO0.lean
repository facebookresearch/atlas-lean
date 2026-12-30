/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.MSO0
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.FinCases

/-! # Tests for MSO₀ on words -/

namespace Cslib.Logic.MSO0.Tests

open Formula

-- The first track contains just the position carrying `true`.
example : [(false, fun _ => false), (true, fun _ => true)] ∈
    (letter (0 : Fin 1) true).language := by
  intro i hi
  fin_cases i
  · contradiction
  · rfl

-- An empty track is included in every letter predicate but is not a singleton.
example : [] ∈ (letter (0 : Fin 1) true).language := fun i => i.elim0
example : [] ∉ (sing (A := Bool) (0 : Fin 1)).language := by
  rintro ⟨i, _⟩
  exact i.elim0

-- Even at the end of a finite word, succession does not wrap or stutter.
example : [(true, fun _ => true)] ∉ (suc (0 : Fin 1) 0).language := by
  rintro ⟨i, j, _, _, h⟩
  exact h.lt.ne (Subsingleton.elim (α := Fin 1) i j)

-- The first two tracks mark positions `i` and `j`, in that order.
private def marked (i j : ℕ) : ωSequence (Bool × (Fin 2 → Bool)) :=
  ⟨fun p => (false, fun t => if t = 0 then decide (p = i) else decide (p = j))⟩

example (i j : ℕ) : marked i j ∈ (suc 0 1).omegaLanguage ↔ i + 1 = j := by
  change (∃ a b : ℕ, {p | decide (p = i) = true} = {a} ∧
    {p | decide (p = j) = true} = {b} ∧ a ⋖ b) ↔ _
  simp [Set.ofPred_eq_eq_singleton]

-- The bound variable is the last track and ranges over arbitrary sets, including `univ`.
example (w : ωSequence (Bool × (Fin 1 → Bool))) :
    w ∈ (allSet (subset 1 0)).omegaLanguage ↔ ∀ i, (w i).2 0 = true := by
  change (∀ s : Set ℕ, s ⊆ {i | (w i).2 0 = true}) ↔ _
  exact ⟨fun h i => h Set.univ (Set.mem_univ i), fun h i j _ => h j⟩

-- Only an infinite witness can contain every subset of ℕ.
example : (exSet (allSet (subset 1 0)) : Formula Bool 0).realize
    (fun _ => (∅ : Set ℕ)) Fin.elim0 := by
  apply (realize_exSet ..).mpr
  exact ⟨Set.univ, fun s => Set.subset_univ s⟩

-- A free membership atom becomes an inclusion with the singleton track on the left.
example : translate (MonadicOrder.Formula.mem (P := Bool) (0 : Fin 1) (0 : Fin 1)) =
    subset 1 0 := rfl

-- Strict order works across any distance and is not just the successor relation.
example (i j : ℕ) : marked i j ∈
    (translate (MonadicOrder.Formula.lt (m := 0) (0 : Fin 2) 1)).omegaLanguage ↔ i < j := by
  let elem : Fin 2 → ℕ := fun t => if t = 0 then i else j
  have he : (fun t => {p | ((marked i j).get p).2 t = true}) =
      Fin.append (Fin.elim0 : Fin 0 → Set ℕ) (fun t => {elem t}) := by
    funext t
    ext p
    fin_cases t <;> simp [marked, elem]
  change (translate _).realize _ _ ↔ _
  rw [he, realize_translate]
  rfl

-- An existential position binder cannot be witnessed by the empty subset.
example : ¬ (translate (MonadicOrder.Formula.ex (.pred true 0) : MonadicOrder.Sentence Bool)).realize
    (fun a => {i | ([] : List Bool).get i = a}) Fin.elim0 := by
  rw [realize_translate_word]
  exact fun h => h fun i => i.elim

end Cslib.Logic.MSO0.Tests
