/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Matroid.DowlingGeometry

open Matroid.DowlingGeometry Set

private abbrev P := Point (Fin 2)

private def R : Set ((Fin 2 × Bool) × (Fin 2 × Bool) × (Fin 2 × Bool)) :=
  {((0, false), (1, false), (0, true)), ((0, false), (1, false), (1, true))}

private def firstLine : Set P :=
  {.inr (1, some (0, false)), .inr (0, some (1, false)), .inr (2, some (0, true))}

private def secondLine : Set P :=
  {.inr (1, some (0, false)), .inr (0, some (1, false)), .inr (2, some (1, true))}

private lemma firstLine_mem : firstLine ∈ lines R :=
  Or.inr (Or.inr (Or.inr ⟨(0, false), (1, false), (0, true), by simp [R], rfl⟩))

private lemma secondLine_mem : secondLine ∈ lines R :=
  Or.inr (Or.inr (Or.inr ⟨(0, false), (1, false), (1, true), by simp [R], rfl⟩))

-- The inverse triples include this non-cyclic ordering of the sides.
example : ({.inr (2, some (0, false)), .inr (1, some (0, true)), .inr (0, none)} : Set P)
    ∈ lines R :=
  Or.inr (Or.inl ⟨0, 2, 1, 0, by decide, by decide, by decide, rfl⟩)

-- Different length-three relators can prescribe distinct lines with a common pair.
example : ¬(lines R).Pairwise (fun L K => (L ∩ K).ncard ≤ 1) := by
  intro h
  have hne : firstLine ≠ secondLine := by
    intro heq
    have hp : (Sum.inr (2, some (0, true)) : P) ∈ secondLine :=
      heq ▸ (by simp [firstLine] : (Sum.inr (2, some (0, true)) : P) ∈ firstLine)
    simp [secondLine] at hp
  let I : Set P := {.inr (1, some (0, false)), .inr (0, some (1, false))}
  have hI : I.ncard = 2 := ncard_eq_two.mpr ⟨_, _, by decide, rfl⟩
  have hsub : I ⊆ firstLine ∩ secondLine := by simp [I, firstLine, secondLine, insert_subset]
  have hlo := ncard_le_ncard hsub
  have hhi := h firstLine_mem secondLine_mem hne
  omega

private abbrev Q := Point Empty

private def emptyRelators : Set ((Empty × Bool) × (Empty × Bool) × (Empty × Bool)) := ∅

private def emptyLine : Fin 4 → Finset Q
  | 0 => {.inl 0, .inl 1, .inr (0, none)}
  | 1 => {.inl 1, .inl 2, .inr (1, none)}
  | 2 => {.inl 2, .inl 0, .inr (2, none)}
  | 3 => {.inr (0, none), .inr (1, none), .inr (2, none)}

private lemma empty_side_eq (i : Fin 3) :
    {p : Q | p = .inl i ∨ p = .inl (i + 1) ∨ ∃ a, p = .inr (i, a)} =
      (emptyLine (i.castLE (by decide)) : Set Q) := by
  ext p
  rcases p with j | ⟨j, a⟩
  · fin_cases i <;> fin_cases j <;> simp [emptyLine]
  rcases a with _ | ⟨s, _⟩
  · fin_cases i <;> fin_cases j <;> simp [emptyLine]
  · exact s.elim

private lemma lines_empty :
    lines emptyRelators = range (fun i => ↑(emptyLine i) : Fin 4 → Set Q) := by
  ext L
  constructor
  · rintro (⟨i, rfl⟩ | ⟨s, _⟩ | rfl | ⟨⟨s, _⟩, _⟩)
    · exact ⟨i.castLE (by decide), (empty_side_eq i).symm⟩
    · exact s.elim
    · exact ⟨3, by simp [emptyLine]⟩
    · exact s.elim
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ⟨0, (empty_side_eq 0).symm⟩
    · exact Or.inl ⟨1, (empty_side_eq 1).symm⟩
    · exact Or.inl ⟨2, (empty_side_eq 2).symm⟩
    · exact Or.inr (Or.inr (Or.inl (by simp [emptyLine])))

private lemma empty_compatible : (lines emptyRelators).Pairwise
    (fun L K => (L ∩ K).ncard ≤ 1) := by
  rw [lines_empty]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have h : ∀ i j : Fin 4, emptyLine i ≠ emptyLine j →
      (emptyLine i ∩ emptyLine j).card ≤ 1 := by decide
  rw [← Finset.coe_inter, ncard_coe_finset]
  exact h i j (fun hij => hne (congrArg (fun L : Finset Q => (L : Set Q)) hij))

-- A compatible presentation gives a rank-three matroid with a dependent identity line.
example : (matroid emptyRelators empty_compatible).eRank = 3 := eRank_eq empty_compatible

example : (matroid emptyRelators empty_compatible).closure {.inr (0, none), .inr (1, none)} =
    {.inr (0, none), .inr (1, none), .inr (2, none)} := by
  apply closure_eq_of_two_subset_line empty_compatible
  · exact ncard_eq_two.mpr ⟨_, _, by decide, rfl⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  · simp [insert_subset]
