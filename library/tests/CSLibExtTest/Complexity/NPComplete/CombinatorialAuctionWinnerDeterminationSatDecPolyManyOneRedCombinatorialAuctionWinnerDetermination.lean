/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDeterminationSatDecPolyManyOneRedCombinatorialAuctionWinnerDetermination

/-!
# Tests of the reduction from SAT to combinatorial auction winner determination

A single polynomial-time map must preserve acceptance, contradiction and decoding failure.
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination

private theorem accepts (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  simp only [satDec, SATLang, Set.mem_ofPred_eq, IsSATEncoded, encodeCNF_injective.eq_iff,
    exists_eq_left, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    combinatorialAuctionWinnerDeterminationDec
      (f (encodeCNF [[(5, true), (9, false)], [(5, false)]])) = true ∧
    combinatorialAuctionWinnerDeterminationDec
      (f (encodeCNF [[(5, true)], [(5, false)]])) = false ∧
    combinatorialAuctionWinnerDeterminationDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_combinatorialAuctionWinnerDetermination
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, accepts]
    refine ⟨fun _ => false, ?_⟩
    simp
  · rw [← h, ← Bool.not_eq_true, accepts]
    rintro ⟨v, hv⟩
    have ht := hv [(5, true)] (by simp)
    have hf' := hv [(5, false)] (by simp)
    simp at ht hf'
    simp_all
  · have hbad : [] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hl := congrArg List.length he
      rw [encodeCNF_length, List.length_nil] at hl
      omega
    rw [← h, satDec, ite_eq_right hbad]
