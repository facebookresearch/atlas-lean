/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free
open Cslib.CookLevin

-- The same polynomial map handles a satisfiable formula, conflicting units and malformed input.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    partitionIntoCliquesK4FreeDec (f (encodeCNF [[(2, true), (5, false)], [(2, false)]])) = true ∧
    partitionIntoCliquesK4FreeDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    partitionIntoCliquesK4FreeDec (f []) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_partitionIntoCliquesK4Free
  refine ⟨f, hp, ?_⟩
  rw [← h, ← h, ← h]
  have yes : encodeCNF [[(2, true), (5, false)], [(2, false)]] ∈ SATLang := by
    refine ⟨_, rfl, fun _ => false, ?_⟩
    simp
  have no : encodeCNF [[(2, true)], [(2, false)]] ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    rw [encodeCNF_injective he] at hv
    simp at hv
  have malformed : [] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    have hl := encodeCNF_length φ
    rw [he, List.length_nil] at hl
    omega
  simp [satDec, yes, no, malformed]
