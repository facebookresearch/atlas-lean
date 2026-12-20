/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to multipurpose open-shop makespan
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open ComplexityTheory

private def satisfiable : CNF := [[(0, true)], [(1, false)]]
private def contradictory : CNF := [[(0, true)], [(0, false)]]

-- The same polynomial-time reduction accepts the consistent instance and rejects both the
-- contradictory instance and an input lacking the required CNF header.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multipurposeOpenShopMakespanDec (f (encodeCNF satisfiable)) = true ∧
    multipurposeOpenShopMakespanDec (f (encodeCNF contradictory)) = false ∧
    multipurposeOpenShopMakespanDec (f []) = false := by
  obtain ⟨f, hpoly, hcorrect⟩ := satDec_polyManyOneRed_multipurposeOpenShopMakespan
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec_encodeCNF]
    refine ⟨fun x => x == 0, ?_⟩
    intro C hC
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  · rw [← hcorrect, Bool.eq_false_iff]
    rw [show satDec (encodeCNF contradictory) ≠ true ↔ ¬ CNFSat contradictory from
      not_congr (satDec_encodeCNF contradictory)]
    rintro ⟨v, hv⟩
    have forced (b : Bool) (h : [(0, b)] ∈ contradictory) : v 0 = b := by
      obtain ⟨x, c, hmem, heq⟩ := hv [(0, b)] h
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact heq
    have ht := forced true (by simp [contradictory])
    have hf := forced false (by simp [contradictory])
    exact Bool.noConfusion (ht.symm.trans hf)
  · rw [← hcorrect]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan
