/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.TwoDimensionalAutomata

/-! # Tests for undecidability of picture automaton universality -/

namespace Cslib.TwoDimensionalAutomataWanted

open Cslib.Decidability

private def turns : Automaton :=
  ⟨2, 3, 0, 2, [(0, some 0, 1, true), (0, some 1, 1, true),
    (1, none, 2, false), (1, some 0, 2, false), (1, some 1, 2, false)]⟩

private theorem read_two {h w : ℕ} (p : Picture 2 h w) (r c : ℕ) :
    p.read r c = none ∨ p.read r c = some 0 ∨ p.read r c = some 1 := by
  unfold Picture.read
  split
  · right
    rename_i hi
    have ha := (p ⟨r - 1, by omega⟩ ⟨c - 1, by omega⟩).isLt
    simp only [Option.some.injEq]
    omega
  · exact Or.inl rfl

-- The head moves down and then right, including along the lower border of a one-row picture.
example : universal turns := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
  · intro t ht
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [turns]
  · intro h w hh hw p
    have hr₁ : 1 ≤ h + 1 := by omega
    have hc₁ : 1 ≤ w + 1 := by omega
    have hr : 2 ≤ h + 1 := by omega
    have hc : 2 ≤ w + 1 := by omega
    have hfirst : turns.Step p (0, 1, 1) (1, 2, 1) := by
      refine ⟨by decide, hr₁, hc₁, hr, hc₁, true, ?_, rfl⟩
      have hi : 0 < 1 ∧ 1 ≤ h ∧ 0 < 1 ∧ 1 ≤ w :=
        ⟨by omega, by omega, by omega, by omega⟩
      rcases read_two p 1 1 with hn | hx | hx
      · simp [Picture.read, hi] at hn
      · simp [hx, turns]
      · simp [hx, turns]
    have hsecond : turns.Step p (1, 2, 1) (2, 2, 2) := by
      refine ⟨by decide, hr, hc₁, hr, hc, false, ?_, rfl⟩
      rcases read_two p 2 1 with he | he | he <;> simp [he, turns]
    exact ⟨2, 2, (Relation.ReflTransGen.single hfirst).tail hsecond⟩

private def acceptsZero : Automaton := ⟨2, 2, 0, 1, [(0, some 0, 1, false)]⟩

private def allOne : Picture acceptsZero.alphabetSize 1 2 := fun _ _ ↦ ⟨1, by decide⟩

-- A well-formed automaton with a transition can still reject a nonempty picture.
example : acceptsZero.WellFormed ∧ ¬universal acceptsZero := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
  · intro t ht
    simp only [acceptsZero, List.mem_singleton] at ht
    subst t
    simp [acceptsZero]
  · intro h
    obtain ⟨r, c, hr⟩ := h.2 1 2 (by decide) (by decide) allOne
    have ht : ∀ config, Relation.ReflTransGen (acceptsZero.Step allOne) (0, 1, 1) config →
        config = (0, 1, 1) := by
      intro config hconfig
      induction hconfig with
      | refl => rfl
      | tail _ hs ih =>
        subst_vars
        obtain ⟨_, _, _, _, _, d, hm, _⟩ := hs
        have hread : allOne.read 1 1 = some 1 := rfl
        change ((0, allOne.read 1 1, _, d) : Transition) ∈ acceptsZero.transitions at hm
        rw [hread] at hm
        simp [acceptsZero] at hm
    have hstate := congrArg Prod.fst (ht _ hr)
    change 1 = 0 at hstate
    cases hstate

private def malformed : Automaton := ⟨2, 2, 0, 0, [(0, some 1, 1, true)]⟩

-- The accepting initial state gives an empty accepting run on every picture.
-- The outgoing transition at that state still disqualifies the description.
example : (∀ h w, ∀ p : Picture malformed.alphabetSize h w, malformed.Accepts p) ∧
    ¬universal malformed := by
  refine ⟨fun _ _ _ ↦ ⟨1, 1, .refl⟩, fun h ↦ ?_⟩
  have ht : ((0, some 1, 1, true) : Transition) ∈ malformed.transitions := by decide
  exact (h.1.2.2 _ ht).2.1 rfl

example : ¬ComputablePred universal :=
  fun h ↦ not_tm2Decidable_universal (tm2Decidable_iff_computablePred.mpr h)

end Cslib.TwoDimensionalAutomataWanted
