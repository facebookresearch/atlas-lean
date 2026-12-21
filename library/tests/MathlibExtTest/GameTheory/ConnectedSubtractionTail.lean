/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ConnectedSubtractionTail
import Mathlib.Tactic

/-! # Connected subtraction on a triangle with a pendant path -/

open MathlibExt.GameTheory.ConnectedSubtractionTail SimpleGraph Finset

private abbrev triangle : SimpleGraph (Fin 3) := ⊤

-- A two-vertex cut can be entirely in the core. Removing the whole triangle plus two
-- path vertices instead leaves a detached five-vertex path. Both keys lift to actual cuts.
example : (∃ t, Cut triangle 0 {2, 5} univ 7 {0} t ∧ t.card = 7) ∧
    (∃ t, Cut triangle 0 {2, 5} univ 7 ∅ t ∧ t.card + 2 = 7) := by
  constructor
  · apply (mem_choices (d := 0)).mp
    rw [choice_conditions]; simp; decide
  · apply mem_choices.mp
    rw [choice_conditions]; simp

-- The cardinality condition alone admits removing the root and one path vertex. It is
-- illegal: the surviving triangle edge would have no connection to the surviving path.
example : ¬ (({1, 2} : Finset (Fin 3)), 1) ∈ choices triangle 0 {2, 5} univ 7 := by
  rw [choice_conditions]; simp

-- Here the survivor could stay connected, but the removed nonroot vertex and the removed
-- tail vertex cannot be connected to one another inside the deleted set.
example : ¬ (({0, 1} : Finset (Fin 3)), 1) ∈ choices triangle 0 {2, 5} univ 7 := by
  rw [choice_conditions]; simp; decide

-- Removing one interior path vertex also fails: both nonempty intervals cannot survive.
example : ¬ Cut triangle 0 {1} univ 4 univ {0, 2, 3} := by
  intro h
  obtain ⟨b, ht, hb⟩ := interval_of_preconnected _ _ _ _ h.2.2.2.2.1
  rw [hb univ_nonempty] at ht
  exact (by decide : ({0, 2, 3} : Finset ℕ) ≠ Ico 0 (0 + ({0, 2, 3} : Finset ℕ).card)) ht

-- Only the five-vertex whole-board deletion is legal. In particular its nimber is one,
-- not zero (which it would be if a nonempty remainder were mandatory).
example : nimber triangle 0 {5} univ 2 = 1 := by
  have keys : choices triangle 0 {5} univ 2 = {(∅, 2)} := by
    ext ⟨r, d⟩
    simp only [choice_conditions, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hr, hd, _, hl, _⟩
      rw [card_sdiff_of_subset hr, card_univ, Fintype.card_fin] at hl
      have hc : r.card ≤ 3 := (card_le_univ r).trans_eq (Fintype.card_fin 3)
      exact ⟨card_eq_zero.mp (by omega), by omega⟩
    · rintro ⟨rfl, rfl⟩; simp
  have empty : nimber triangle 0 {5} ∅ 0 = 0 := by
    rw [nimber.eq_def]; apply Nat.eq_zero_of_le_zero; apply Nat.sInf_le
    rintro ⟨r, d⟩ hr; obtain ⟨hs, hd, hp, _⟩ := choice_conditions.mp hr
    simp_all
  rw [nimber.eq_def, keys]
  simp only [mem_singleton, forall_eq, Nat.sub_self, empty]
  apply le_antisymm (Nat.sInf_le (by decide : (0 : ℕ) ≠ 1))
  have h := Nat.sInf_mem (s := {m : ℕ | 0 ≠ m}) ⟨1, by decide⟩
  exact Nat.pos_of_ne_zero (Ne.symm h)
