/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCommonStringPartitionSatDecPolyManyOneRedMinimumCommonStringPartition

namespace CSLibExtTest.Complexity.NPComplete.MinimumCommonStringPartition

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition

/-- One polynomial-time map sends a satisfiable formula to a yes-instance, a contradictory
formula to a no-instance, and a truncated formula encoding to a no-instance. -/
example :
    ∃ r : List Bool → List Bool, IsPolyTime r ∧
      minimumCommonStringPartitionDec (r (encodeCNF [[(0, true), (1, false)], [(0, false)]])) =
        true ∧
      minimumCommonStringPartitionDec (r (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      minimumCommonStringPartitionDec (r [true]) = false := by
  obtain ⟨r, hr, h⟩ := satDec_polyManyOneRed_minimumCommonStringPartition
  refine ⟨r, hr, ?_, ?_, ?_⟩ <;> rw [← h]
  · have hs : CNFSat [[(0, true), (1, false)], [(0, false)]] := by
      refine ⟨fun _ => false, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨1, false, by simp, rfl⟩
      · simp only [List.mem_singleton] at hc
        subst c
        exact ⟨0, false, by simp, rfl⟩
    have hy : IsSATEncoded (encodeCNF [[(0, true), (1, false)], [(0, false)]]) :=
      ⟨_, rfl, hs⟩
    simp [satDec, SATLang, hy]
  · have hs : ¬ CNFSat [[(0, true)], [(0, false)]] := by
      rintro ⟨v, hv⟩
      obtain ⟨a, b, hm, he⟩ := hv [(0, true)] (by simp)
      obtain ⟨c, d, hn, hf⟩ := hv [(0, false)] (by simp)
      simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := hn
      rw [he] at hf
      contradiction
    have hno : ¬ IsSATEncoded (encodeCNF [[(0, true)], [(0, false)]]) := by
      rintro ⟨φ, hφ, hsat⟩
      exact hs (encodeCNF_injective hφ ▸ hsat)
    simp [satDec, SATLang, hno]
  · have hnone : decodeCNF [true] = none := rfl
    have hno : ¬ IsSATEncoded [true] := by
      rintro ⟨φ, hφ, -⟩
      have hpositive := (decodeCNF_eq_some_iff _ _).mpr hφ.symm
      rw [hnone] at hpositive
      contradiction
    simp [satDec, SATLang, hno]

end CSLibExtTest.Complexity.NPComplete.MinimumCommonStringPartition
