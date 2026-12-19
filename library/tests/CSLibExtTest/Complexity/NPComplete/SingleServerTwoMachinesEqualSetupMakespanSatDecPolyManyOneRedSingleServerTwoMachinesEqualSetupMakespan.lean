/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanSatDecPolyManyOneRedSingleServerTwoMachinesEqualSetupMakespan

/-!
# Tests for the SAT reduction to `P2;S1|s_i=s|Cmax`

Checks a schedule that uses both machines with staggered setups, an instance rejected only
because the two setups would overlap on the single server, and undecodable input. A corollary of
the reduction distinguishes satisfiable and unsatisfiable CNF encodings and malformed SAT input.

Source:
N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common
server", Discrete Applied Mathematics 102 (2000), 223-243,
doi:10.1016/S0166-218X(99)00206-1.
-/

namespace CSLibExtTest.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanSatDecPolyManyOneRedSingleServerTwoMachinesEqualSetupMakespan

open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

/-- Setup time `1`, jobs of lengths `3` and `2`, bound `4`: job `0` is set up on machine `0` during
`[0, 1)`, job `1` on machine `1` during `[1, 2)`, and both finish at time `4`. -/
private def positive : SingleServerTwoMachinesEqualSetupMakespanInstance := (1, [3, 2], 4)

private theorem positive_feasible : SingleServerTwoMachinesEqualSetupMakespanFeasible positive := by
  refine ⟨fun j => ⟨j.val, j.isLt⟩, fun j => j.val, ⟨?_, ?_⟩, ?_⟩ <;> decide

private theorem positive_accepted :
    singleServerTwoMachinesEqualSetupMakespanDec (bitEncode positive) = true := by
  classical
  simp [singleServerTwoMachinesEqualSetupMakespanDec, WellFormed, positive_feasible]

/-- Setup time `1`, two unit jobs, bound `2`: each job must be set up at time `0`, one per
machine, but the server can do only one setup at a time. -/
private def negative : SingleServerTwoMachinesEqualSetupMakespanInstance := (1, [1, 1], 2)

private theorem negative_infeasible :
    ¬ SingleServerTwoMachinesEqualSetupMakespanFeasible negative := by
  rintro ⟨μ, t, ⟨hs, -⟩, hK⟩
  have hd : Disjoint (Finset.Ico (t ⟨0, by decide⟩) (t ⟨0, by decide⟩ + 1))
      (Finset.Ico (t ⟨1, by decide⟩) (t ⟨1, by decide⟩ + 1)) :=
    hs ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h0 : t ⟨0, by decide⟩ + 1 + 1 ≤ 2 := hK ⟨0, by decide⟩
  have h1 : t ⟨1, by decide⟩ + 1 + 1 ≤ 2 := hK ⟨1, by decide⟩
  rw [Finset.disjoint_left] at hd
  have ha : t ⟨0, by decide⟩ ∈ Finset.Ico (t ⟨0, by decide⟩) (t ⟨0, by decide⟩ + 1) :=
    Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  exact hd ha (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private theorem negative_rejected :
    singleServerTwoMachinesEqualSetupMakespanDec (bitEncode negative) = false := by
  classical
  simp [singleServerTwoMachinesEqualSetupMakespanDec, negative_infeasible]

private theorem undecodable_rejected : singleServerTwoMachinesEqualSetupMakespanDec [] = false :=
  rfl

private def satFormula : CNF := [[(3, true), (4, false)], [(3, false), (4, true)]]

private def unsatFormula : CNF := [[(3, true)], [(3, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨3, true, by simp, rfl⟩
  · exact ⟨4, true, by simp, rfl⟩

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(3, true)] (by simp [unsatFormula])
  have hf := hv [(3, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

private theorem sat_encoded_accepted : satDec (encodeCNF satFormula) = true := by
  classical
  have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_satisfiable⟩
  simp only [satDec, ite_eq_left hx]

private theorem unsat_encoded_rejected : satDec (encodeCNF unsatFormula) = false := by
  classical
  have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
    rintro ⟨φ, he, hφ⟩
    exact unsatFormula_unsatisfiable (encodeCNF_injective he ▸ hφ)
  simp [satDec, SATLang, hnot]

private theorem sat_undecodable_rejected : satDec [] = false := by
  classical
  have hnot : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, hnot]

private theorem reduction_distinguishes_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      singleServerTwoMachinesEqualSetupMakespanDec (f (encodeCNF satFormula)) = true ∧
      singleServerTwoMachinesEqualSetupMakespanDec (f (encodeCNF unsatFormula)) = false ∧
      singleServerTwoMachinesEqualSetupMakespanDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_singleServerTwoMachinesEqualSetupMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact sat_encoded_accepted
  · rw [← hcorrect]
    exact unsat_encoded_rejected
  · rw [← hcorrect]
    exact sat_undecodable_rejected

end CSLibExtTest.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanSatDecPolyManyOneRedSingleServerTwoMachinesEqualSetupMakespan
