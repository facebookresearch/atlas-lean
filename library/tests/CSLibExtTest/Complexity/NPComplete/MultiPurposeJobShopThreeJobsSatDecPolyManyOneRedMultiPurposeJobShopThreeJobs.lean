/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsSatDecPolyManyOneRedMultiPurposeJobShopThreeJobs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to the three-job multipurpose-machine job shop
-/

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open Cslib.Logic.LegacyPL
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs

/-- Two compatible unit clauses on distinct variables. -/
private def satisfiable : CNF := [[(1, true)], [(2, false)]]

/-- A pair of conflicting unit clauses and a clause on a second variable. -/
private def unsatisfiable : CNF := [[(1, true)], [(1, false)], [(2, true)]]

example :
    ∃ reduce : List Bool → List Bool,
      IsPolyTime reduce ∧
      multiPurposeJobShopThreeJobsDec (reduce (encodeCNF satisfiable)) = true ∧
      multiPurposeJobShopThreeJobsDec (reduce (encodeCNF unsatisfiable)) = false ∧
      multiPurposeJobShopThreeJobsDec (reduce [true]) = false := by
  obtain ⟨reduce, htime, hcorrect⟩ := satDec_polyManyOneRed_multiPurposeJobShopThreeJobs
  refine ⟨reduce, htime, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec_encodeCNF]
    exact ⟨fun n => n == 1, by simp [satisfiable]⟩
  · rw [← hcorrect, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have h₁ := ha [(1, true)] (by simp [unsatisfiable])
    have h₂ := ha [(1, false)] (by simp [unsatisfiable])
    simp at h₁ h₂
    simp_all
  · rw [← hcorrect]
    exact satDec_of_decodeCNF_eq_none (x := [true]) (by decide)
