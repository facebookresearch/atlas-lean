/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InducedPlanarSubgraphSatDecPolyManyOneRedInducedPlanarSubgraph
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Basic

/-!
# Tests for the reduction to induced planar subgraph
-/

open MetaMathlibExt.Complexity.NPComplete.InducedPlanarSubgraph
open Cslib.CookLevin

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    inducedPlanarSubgraphDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    inducedPlanarSubgraphDec (f (encodeCNF [[(2, true)], [(3, false)]])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_inducedPlanarSubgraph
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h]
  have sat (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
    unfold satDec
    split
    · rename_i hφ
      obtain ⟨ψ, he, hs⟩ := hφ
      exact iff_of_true rfl (encodeCNF_injective he ▸ hs)
    · rename_i hφ
      exact iff_of_false Bool.false_ne_true (fun hs => hφ ⟨φ, rfl, hs⟩)
  rw [← Bool.not_eq_true, sat, sat]
  constructor
  · rintro ⟨v, hv⟩
    have h₁ := hv [(2, true)] (by simp)
    have h₂ := hv [(2, false)] (by simp)
    simp_all
  · exact ⟨fun i => decide (i = 2), by simp⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    inducedPlanarSubgraphDec (f []) = false ∧
    inducedPlanarSubgraphDec (f (encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_inducedPlanarSubgraph
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h]
  have bad : [] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    have := encodeCNF_length φ
    rw [he, List.length_nil] at this
    omega
  have good : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  simp [satDec, bad, good]

example : Cslib.Complexity.NPHard inducedPlanarSubgraphDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_inducedPlanarSubgraph
