/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BanksWinnerHardness
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-! # Tests for the 3SAT reduction to BANKS WINNER -/

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.BanksWinner

example : NPHard banksWinnerDec :=
  NPHard.of_polyManyOneRed sat3Dec_npHard sat3Dec_polyManyOneRed_banksWinner

example : NPComplete banksWinnerDec :=
  NPComplete.mk banksWinner_mem_NP
    (NPHard.of_polyManyOneRed sat3Dec_npHard sat3Dec_polyManyOneRed_banksWinner)

private theorem sat3Dec_encodeCNF (φ : Cslib.Logic.LegacyPL.CNF) :
    sat3Dec (encodeCNF φ) = true ↔ is3 φ = true ∧ Cslib.Logic.LegacyPL.CNFSat φ := by
  unfold sat3Dec
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨ψ, h, h3, hs⟩
    obtain rfl := encodeCNF_injective h
    exact ⟨h3, hs⟩
  · rintro ⟨h3, hs⟩
    exact ⟨φ, rfl, h3, hs⟩

-- The same polynomial-time map handles the empty conjunction, an empty clause, and a pair of
-- complementary unit clauses.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    banksWinnerDec (f (encodeCNF [])) = true ∧
    banksWinnerDec (f (encodeCNF [[]])) = false ∧
    banksWinnerDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := sat3Dec_polyManyOneRed_banksWinner
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, sat3Dec_encodeCNF]
    exact ⟨rfl, ⟨fun _ => false, by simp⟩⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, sat3Dec_encodeCNF]
    rintro ⟨-, v, hv⟩
    obtain ⟨x, b, hx, -⟩ := hv [] (by simp)
    simp at hx
  · rw [← h, Bool.eq_false_iff, ne_eq, sat3Dec_encodeCNF]
    rintro ⟨-, v, hv⟩
    obtain ⟨x, b, hx, hb⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hy, hc⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    rw [hb] at hc
    cases hc
