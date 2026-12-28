/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg

/-! # Concrete black-peg Mastermind instances -/

open MetaMathlibExt BitstringEncoding
open Complexity.NPComplete.MastermindSatisfiabilityBlackPeg
open Complexity.NPComplete.MastermindSatisfiability (blackPegs)

example : WellFormed (4, 3, [([3, 3, 3], 0), ([0, 0, 0], 1),
    ([1, 1, 1], 1), ([2, 2, 2], 1)]) := by
  unfold WellFormed
  decide

example : MastermindSatisfiabilityBlackPegFeasible
    (4, 3, [([3, 3, 3], 0), ([0, 0, 0], 1), ([1, 1, 1], 1), ([2, 2, 2], 1)]) := by
  refine ⟨fun j => j.castLE (by decide), ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide

example : ¬ WellFormed (4, 3, [([0, 1], 1)]) := by
  unfold WellFormed
  decide

example : ¬ MastermindSatisfiabilityBlackPegFeasible (4, 3, [([0, 0, 0], 4)]) := by
  rintro ⟨V, hV⟩
  have h : blackPegs [0, 0, 0] V = 4 := hV ([0, 0, 0], 4) (by simp)
  have hb : blackPegs [0, 0, 0] V ≤ 3 := by
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  omega

example : mastermindSatisfiabilityBlackPegDec (bitEncode
    ((4, 3, [([0, 0, 0], 4)]) : MastermindSatisfiabilityBlackPegInstance)) = false := by
  classical
  simp only [mastermindSatisfiabilityBlackPegDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, V, hV⟩
  have h : blackPegs [0, 0, 0] V = 4 := hV ([0, 0, 0], 4) (by simp)
  have hb : blackPegs [0, 0, 0] V ≤ 3 := by
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  omega

example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    mastermindSatisfiabilityBlackPegDec (f (Cslib.CookLevin.encodeCNF
      [[(0, true)], [(1, false)]])) = true ∧
    mastermindSatisfiabilityBlackPegDec (f (Cslib.CookLevin.encodeCNF
      [[(0, true)], [(0, false)]])) = false ∧
    mastermindSatisfiabilityBlackPegDec (f []) = false := by
  classical
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_mastermindSatisfiabilityBlackPeg
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← hf]
    refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
    refine ⟨[[(0, true)], [(1, false)]], rfl, fun n => decide (n = 0), ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp⟩
    · exact ⟨1, false, by simp⟩
  · rw [← hf]
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨φ, hφ, v, hv⟩
    have he := congrArg Cslib.CookLevin.decodeCNF hφ
    simp only [Cslib.CookLevin.decodeCNF_encodeCNF, Option.some.injEq] at he
    subst φ
    have ht := hv [(0, true)] (by simp)
    have hf := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨x, b, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨x, b, ⟨rfl, rfl⟩, hf⟩ := hf
    exact Bool.noConfusion (ht.symm.trans hf)
  · rw [← hf]
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨φ, hφ, _⟩
    have hlen := congrArg List.length hφ
    simp [Cslib.CookLevin.encodeCNF] at hlen

example : mastermindSatisfiabilityBlackPegDec [] = false := by rfl

example : mastermindSatisfiabilityBlackPegDec (bitEncode
    ((4, 3, [([0, 1], 1)]) : MastermindSatisfiabilityBlackPegInstance)) = false := by
  classical
  simp [mastermindSatisfiabilityBlackPegDec, WellFormed]

example : mastermindSatisfiabilityBlackPegDec (bitEncode
    ((4, 3, [([3, 3, 3], 0), ([0, 0, 0], 1), ([1, 1, 1], 1), ([2, 2, 2], 1)]) :
      MastermindSatisfiabilityBlackPegInstance)) = true := by
  classical
  simp only [mastermindSatisfiabilityBlackPegDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun j => j.castLE (by decide), ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide
