/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacitySatDecPolyManyOneRedUndirectedTwoCommodityIntegralFlowUnitCapacity
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity

private def satisfiable : Cslib.Logic.LegacyPL.CNF :=
  [[(0, true)], [(0, false), (1, true)]]

private def inconsistent : Cslib.Logic.LegacyPL.CNF :=
  satisfiable ++ [[(1, false)]]

example : ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
    unitCapacityDec (reduce (encodeCNF satisfiable)) = true ∧
    unitCapacityDec (reduce (encodeCNF inconsistent)) = false ∧
    unitCapacityDec (reduce []) = false := by
  obtain ⟨reduce, htime, hdecision⟩ :=
    satDec_polyManyOneRed_undirectedTwoCommodityIntegralFlowUnitCapacity
  refine ⟨reduce, htime, ?_, ?_, ?_⟩
  · rw [← hdecision, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp [satisfiable]⟩
  · rw [← hdecision, Bool.eq_false_iff]
    intro hs
    obtain ⟨value, satisfies⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp hs
    have unitLit (i : ℕ) (p : Bool) (h : [(i, p)] ∈ inconsistent) : value i = p := by
      obtain ⟨j, q, hmem, hval⟩ := satisfies _ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
      exact hval
    have h₀ := unitLit 0 true (by simp [inconsistent, satisfiable])
    have h₁ := unitLit 1 false (by simp [inconsistent])
    obtain ⟨i, p, hmem, hval⟩ :=
      satisfies [(0, false), (1, true)] (by simp [inconsistent, satisfiable])
    rcases List.mem_cons.mp hmem with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [h₀] at hval
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      simp [h₁] at hval
  · rw [← hdecision]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by rfl)

end CSLibExtTest.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity
