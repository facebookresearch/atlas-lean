/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LocatingDominatingSetHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # The reduction distinguishes empty formulas, empty clauses and malformed input -/

open MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

-- The empty conjunction is true, a conjunction containing the empty clause is false,
-- and neither the empty string nor the empty formula with a trailing bit is a valid code.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    locatingDominatingSetDec (f (encodeCNF [])) = true ∧
    locatingDominatingSetDec (f (encodeCNF [[(0, true)], [(0, true)]])) = true ∧
    locatingDominatingSetDec (f (encodeCNF [[]])) = false ∧
    locatingDominatingSetDec (f []) = false ∧
    locatingDominatingSetDec (f [false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_locatingDominatingSet
  have bad (x : List Bool) (hx : decodeCNF x = none) : satDec x = false := by
    have hn : x ∉ SATLang := by
      rintro ⟨φ, rfl, -⟩
      rw [decodeCNF_encodeCNF] at hx
      contradiction
    simp [satDec, hn]
  refine ⟨f, hf, ?_, ?_, ?_, (h _).symm.trans (bad _ rfl), (h _).symm.trans (bad _ rfl)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    simp at hc
    exact ⟨0, true, by simp [hc], rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
