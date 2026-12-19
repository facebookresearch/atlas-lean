/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HittingSetSatDecPolyManyOneRedHittingSet
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reduction to HITTING SET

The reduction supplies a polynomial-time map preserving both satisfiable and inconsistent
formulas, and rejects an undecodable input.
-/

open MetaMathlibExt.Complexity.NPComplete.HittingSet
open Cslib.CookLevin

private theorem satisfiable_example : CNFSat [[(0, true), (1, false)], [(1, true)]] := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem inconsistent_example : ¬ CNFSat [[(0, true)], [(0, false)]] := by
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hm, ht⟩ := hv [(0, true)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨x, b, hm, hf⟩ := hv [(0, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  rw [ht] at hf
  cases hf

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      hittingSetDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
      hittingSetDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      hittingSetDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_hittingSet
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he]
    exact (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr satisfiable_example
  · rw [← he, Bool.eq_false_iff]
    intro h
    exact inconsistent_example ((Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp h)
  · rw [← he]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      ∀ φ : CNF, hittingSetDec (f (encodeCNF φ)) = true ↔ CNFSat φ := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_hittingSet
  refine ⟨f, hf, fun φ => ?_⟩
  rw [← he]
  exact Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF φ

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      hittingSetDec (f (encodeCNF [])) = true ∧
      hittingSetDec (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_hittingSet
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← he]
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp h
    obtain ⟨x, b, hx, _⟩ := hv [] (by simp)
    simp at hx
