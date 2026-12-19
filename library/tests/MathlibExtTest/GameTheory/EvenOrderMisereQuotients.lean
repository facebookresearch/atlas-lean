/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EvenOrderMisereQuotients
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MisereQuotient

namespace MathlibExtTest.GameTheory.EvenOrderMisereQuotients

-- n is the sum of n copies of the one-move game; deleting a star is the only move.
private def turns : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => {n}

private lemma mem_turns (n z : ℕ) : z ∈ turns n ↔ z + 1 = n := by cases n <;> simp [turns]

private def counters : Rules ℕ where
  options := turns
  rank := id
  lt_rank := by rintro (_ | n) y h <;> simp_all [turns]
  terminal x := by cases x <;> simp [turns]
  move_add := by
    intro x y z
    simp only [mem_turns]
    constructor
    · intro h
      cases x with
      | zero => exact Or.inr ⟨z, by omega, by omega⟩
      | succ x => exact Or.inl ⟨x, rfl, by omega⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> omega

private abbrev U : AddSubmonoid ℕ := ⊤
private abbrev C := outcomeCongruence counters U
private def cl (n : ℕ) : C.Quotient := C.mk' ⟨n, AddSubmonoid.mem_top _⟩

private lemma closes : Hereditary counters U := fun _ _ _ _ => AddSubmonoid.mem_top _

-- All contexts identify n+2 with n, not just the context 0.
private lemma cl_two (n : ℕ) : cl (n + 2) = cl n := by
  apply C.eq.mpr
  intro h
  change counters.Loses (n + 2 + h.val) ↔ counters.Loses (n + h.val)
  convert loses_add_two_stars counters (s := 1) rfl (n + h.val) using 2
  omega

private lemma different : cl 1 ≠ cl 0 := by
  have : Nontrivial U := ⟨⟨1, by trivial⟩, ⟨0, by trivial⟩, fun h =>
    Nat.one_ne_zero (congrArg Subtype.val h)⟩
  exact class_ne_of_move counters U closes ⟨1, by trivial⟩ ⟨0, by trivial⟩ (by decide)

private def fromBit : Bool → C.Quotient
  | false => cl 0
  | true => cl 1

private lemma fromBit_bijective : Function.Bijective fromBit := by
  constructor
  · rintro ( _ | _ ) ( _ | _ ) he <;> first | rfl | exact (different he).elim | exact (different he.symm).elim
  · intro q
    induction q using AddCon.induction_on with
    | H x =>
      change ∃ b, fromBit b = cl x.val
      induction x.val using Nat.twoStepInduction with
      | zero => exact ⟨false, rfl⟩
      | one => exact ⟨true, rfl⟩
      | more n h _ => simpa only [cl_two] using h

example : Nat.card C.Quotient = 2 := by
  simpa using (Nat.card_congr (Equiv.ofBijective fromBit fromBit_bijective)).symm

example : Even (Nat.card C.Quotient) := by
  have : Finite C.Quotient := Finite.of_surjective fromBit fromBit_bijective.2
  have : Nontrivial C.Quotient := ⟨cl 1, cl 0, different⟩
  exact even_card_quotient counters U closes

-- Check misère orientation concretely: terminal wins, star loses, two stars win.
example : ¬ counters.Loses 0 ∧ counters.Loses 1 ∧ ¬ counters.Loses 2 := by
  have h₀ : ¬ counters.Loses 0 := by
    rw [loses_iff]
    exact fun h => Finset.not_nonempty_empty h.1
  have h₁ : counters.Loses 1 := by
    rw [loses_iff]
    change ({0} : Finset ℕ).Nonempty ∧ ∀ y ∈ ({0} : Finset ℕ), ¬ counters.Loses y
    simpa using h₀
  exact ⟨h₀, h₁, ((loses_add_two_stars counters (s := 1) rfl 0).not).mpr h₀⟩

end MathlibExtTest.GameTheory.EvenOrderMisereQuotients
