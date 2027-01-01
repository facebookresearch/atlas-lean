/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to capacitated vehicle routing on trees

The same polynomial-time map sends two concrete satisfiable and unsatisfiable formulas to a
routing yes-instance and no-instance, respectively, and rejects malformed SAT input.
-/

namespace CSLibExtTest.Complexity.NPComplete.CapacitatedVehicleRoutingTrees

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

private def unsatisfiable : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    capacitatedVehicleRoutingTreesDec (f (encodeCNF satisfiable)) = true ∧
    capacitatedVehicleRoutingTreesDec (f (encodeCNF unsatisfiable)) = false ∧
    capacitatedVehicleRoutingTreesDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_capacitatedVehicleRoutingTrees
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₀ : v 0 = false := by
      obtain ⟨x, b, hx, hxb⟩ := hv [(0, false)] (by simp [unsatisfiable])
      simp only [List.mem_singleton, Prod.mk.injEq] at hx
      simpa [hx.1, hx.2] using hxb
    have h₁ : v 1 = false := by
      obtain ⟨x, b, hx, hxb⟩ := hv [(1, false)] (by simp [unsatisfiable])
      simp only [List.mem_singleton, Prod.mk.injEq] at hx
      simpa [hx.1, hx.2] using hxb
    obtain ⟨x, b, hx, hxb⟩ := hv [(0, true), (1, true)] (by simp [unsatisfiable])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · have hnil : ([] : List Bool) ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hlen := encodeCNF_length φ
      simp only [he, List.length_nil] at hlen
      omega
    rw [← h]
    simp [satDec, hnil]

end CSLibExtTest.Complexity.NPComplete.CapacitatedVehicleRoutingTrees
