/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BayesianStackelbergCommitmentSatDecPolyManyOneRedBayesianStackelbergCommitment

import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Tactic

/-!
# Tests of the SAT reduction to Bayesian Stackelberg commitment

One polynomial-time map preserves satisfiable and inconsistent formulas, the empty conjunction,
an empty clause, and a malformed nonempty input.
-/

namespace CSLibExtTest.Complexity.NPComplete.BayesianStackelbergCommitmentSatDecPolyManyOneRedBayesianStackelbergCommitment

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    bayesianStackelbergCommitmentDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false), (1, true)]])) = true ∧
    bayesianStackelbergCommitmentDec
      (f (encodeCNF [[(0, true)], [(0, false), (1, true)], [(1, false)]])) = false ∧
    bayesianStackelbergCommitmentDec (f (encodeCNF [])) = true ∧
    bayesianStackelbergCommitmentDec (f (encodeCNF [[]])) = false ∧
    bayesianStackelbergCommitmentDec (f [true, false]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_bayesianStackelbergCommitment
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ha := hv [(0, true)] (by simp)
    have hb := hv [(0, false), (1, true)] (by simp)
    have hc := hv [(1, false)] (by simp)
    simp at ha hc hb
    rcases hb with ⟨x, h | h⟩
    · rcases h with ⟨rfl, h⟩
      simp [ha] at h
    · rcases h with ⟨rfl, h⟩
      simp [hc] at h
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.BayesianStackelbergCommitmentSatDecPolyManyOneRedBayesianStackelbergCommitment
