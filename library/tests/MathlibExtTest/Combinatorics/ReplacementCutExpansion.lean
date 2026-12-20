/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ReplacementCutExpansion

/-! # A replacement product with parallel labels and a loop at every port

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.5, Problem 4.9(3)–(4), p. 125, asks for positive edge
expansion and the upper obstruction. The following four-vertex example and exact cut counts
are chosen here: each port has two cloud moves that cross to the other port, one cloud loop,
and one external move. Its optimum is $1/4$; the general lower bound only promises $1/8$. -/

open Finset MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

private def big : RotationMap Bool Bool where
  rot p := (!p.1, p.2)
  rot_rot := by rintro ⟨v, k⟩; simp

private def little : RotationMap Bool (Fin 3) where
  rot p := (if p.2 = 2 then p.1 else !p.1, p.2)
  rot_rot := by rintro ⟨k, i⟩; by_cases h : i = 2 <;> simp [h]

private abbrev graph := ordinaryReplacement big little

example : Fintype.card (Fin 3 ⊕ Unit) = 4 := by decide

example : graph.rot ((true, false), .inl 2) = ((true, false), .inl 2) ∧
    graph.rot ((true, false), .inr ()) = ((false, false), .inr ()) := by decide +kernel

private lemma outer_bound : HalfCutExpansion big 1 := by
  have h : ∀ S : Finset Bool, 2 * S.card ≤ 2 → 2 * S.card ≤ big.crossingDarts S := by decide +kernel
  intro S hS
  have hi := h S (by simpa using hS)
  simpa using (show (2 : ℝ) * S.card ≤ big.crossingDarts S by exact_mod_cast hi)

private lemma inner_bound : HalfCutExpansion little (2 / 3) := by
  have h : ∀ S : Finset Bool, 2 * S.card ≤ 2 → 2 * S.card ≤ little.crossingDarts S := by
    decide +kernel
  intro S hS
  have hi := h S (by simpa using hS)
  norm_num
  exact_mod_cast hi

example : HalfCutExpansion graph (1 / 8) := by
  have h := ordinaryReplacement_expands big little (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 2 / 3) outer_bound inner_bound
  convert h using 1; norm_num

example : graph.crossingDarts ({true} ×ˢ (univ : Finset Bool)) = 2 := by decide +kernel

-- A one-port slice has two outgoing inner darts and one external dart, not four.
example : graph.crossingDarts {(true, false)} = 3 := by
  rw [ordinaryReplacement_cut]
  decide +kernel

example : HalfCutExpansion graph (1 / 4) := by
  have h : ∀ S : Finset (Bool × Bool), 2 * S.card ≤ 4 → S.card ≤ graph.crossingDarts S := by
    decide +kernel
  intro S hS
  have hi := h S (by simpa using hS)
  norm_num
  exact_mod_cast hi

example (e : ℝ) (he : HalfCutExpansion graph e) : e ≤ 1 / 4 := by
  have h := ordinaryReplacement_cap big little (by decide) he
  norm_num at h ⊢; exact h
