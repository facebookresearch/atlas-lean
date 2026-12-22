/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnectedSatDecPolyManyOneRedPartitionIntoCliquesLocallyConnected
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for SAT to PARTITION INTO CLIQUES on locally connected graphs -/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnected

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

private def unsatisfiable : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partitionIntoCliquesLocallyConnectedDec (f (encodeCNF satisfiable)) = true ∧
    partitionIntoCliquesLocallyConnectedDec (f (encodeCNF unsatisfiable)) = false ∧
    partitionIntoCliquesLocallyConnectedDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_partitionIntoCliquesLocallyConnected
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp hs
    obtain ⟨_, _, hm₁, hv₁⟩ := hv [(0, true)] (by simp [unsatisfiable])
    obtain ⟨_, _, hm₂, hv₂⟩ := hv [(0, false)] (by simp [unsatisfiable])
    simp only [List.mem_singleton, Prod.mk.injEq] at hm₁ hm₂
    obtain ⟨rfl, rfl⟩ := hm₁
    obtain ⟨rfl, rfl⟩ := hm₂
    simp_all
  · rw [← h]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)
