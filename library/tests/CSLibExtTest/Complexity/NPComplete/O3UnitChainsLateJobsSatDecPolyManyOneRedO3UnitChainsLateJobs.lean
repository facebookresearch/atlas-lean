/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsSatDecPolyManyOneRedO3UnitChainsLateJobs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to three-machine open shop
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace O3UnitChainsLateJobsSatDecPolyManyOneRedO3UnitChainsLateJobs

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.O3UnitChainsLateJobs

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    o3UnitChainsLateJobsDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    o3UnitChainsLateJobsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    o3UnitChainsLateJobsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_o3UnitChainsLateJobs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun x => decide (x = 1), ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨1, true, by simp, by simp⟩
    · exact ⟨0, false, by simp, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hsat
    have forced (b : Bool) (hb : [(0, b)] ∈ [[(0, true)], [(0, false)]]) : v 0 = b := by
      obtain ⟨x, c, hc, hx⟩ := hv [(0, b)] hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hc)
      exact hx
    exact Bool.noConfusion ((forced true (by simp)).symm.trans (forced false (by simp)))
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

open MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs

/-- A full cyclic batch starts at six. Only the job due at eight finishes late. -/
example : O3UnitChainsNoWaitLateJobsFeasible ([8, 9, 9], [], 1) := by
  refine ⟨fun _ => 6, fun a j => 6 + (a.val + j.val) % 3, ⟨?_, by decide⟩, by decide⟩
  unfold MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
    MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan.Prec
  decide

/-- The same no-wait reduction handles the empty conjunction, an empty clause and bad framing. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    o3UnitChainsNoWaitLateJobsDec (f (encodeCNF [])) = true ∧
    o3UnitChainsNoWaitLateJobsDec (f (encodeCNF [[]])) = false ∧
    o3UnitChainsNoWaitLateJobsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_o3UnitChainsNoWaitLateJobs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end O3UnitChainsLateJobsSatDecPolyManyOneRedO3UnitChainsLateJobs
end CSLibExtTest.Complexity.NPComplete
