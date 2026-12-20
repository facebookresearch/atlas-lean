/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumCoverageLocationSatDecPolyManyOneRedMaximumCoverageLocation

import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to maximum coverage location -/

open MetaMathlibExt.Complexity.NPComplete.MaximumCoverageLocation
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- One map must preserve both answers, including a failure to decode.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maximumCoverageLocationDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    maximumCoverageLocationDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    maximumCoverageLocationDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_maximumCoverageLocation
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← he, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    obtain ⟨x, b, hm, hx⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hn, hy⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
    rcases hm with ⟨rfl, rfl⟩
    rcases hn with ⟨rfl, rfl⟩
    simp [hx] at hy
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none (by decide)

-- Preservation on every input is independent of the choice of Boolean answer.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ x b, maximumCoverageLocationDec (f x) = b ↔ satDec x = b := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_maximumCoverageLocation
  exact ⟨f, hf, fun x b => by rw [he x]⟩
