/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Consequences of the reduction to haplotype inference -/

open Cslib.CookLevin Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony

-- A single polynomial-time map works for satisfiable and unsatisfiable formulas.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, CNFSat φ → haplotypeInferencePureParsimonyDec (f (encodeCNF φ)) = true) ∧
    (∀ φ, ¬CNFSat φ → haplotypeInferencePureParsimonyDec (f (encodeCNF φ)) = false) ∧
    ∀ w, decodeCNF w = none → haplotypeInferencePureParsimonyDec (f w) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_haplotypeInferencePureParsimony
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro φ h
    rw [← he, satDec]
    split_ifs with hx
    · rfl
    · exact (hx ⟨φ, rfl, h⟩).elim
  · intro φ h
    rw [← he, satDec]
    split_ifs with hx
    · obtain ⟨ψ, heq, hs⟩ := hx
      exact (h (encodeCNF_injective heq ▸ hs)).elim
    · rfl
  · intro w hw
    rw [← he, satDec]
    split_ifs with hx
    · obtain ⟨φ, rfl, _⟩ := hx
      simp at hw
    · rfl

example : NPComplete haplotypeInferencePureParsimonyDec :=
  NPComplete.mk haplotypeInferencePureParsimony_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_haplotypeInferencePureParsimony)
