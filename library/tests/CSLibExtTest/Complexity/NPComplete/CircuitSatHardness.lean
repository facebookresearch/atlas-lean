/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircuitSatHardness
import CSLibExt.Complexity.NPComplete.CircuitSatMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-! # 3SAT reduces to CIRCUIT SAT: preserved answers and NP-completeness -/

namespace CSLibExtTest.Complexity.NPComplete.CircuitSatHardness

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.CircuitSat

-- One map sends the empty formula, which every assignment satisfies, to a yes-instance, and the
-- formula with one empty clause, which no assignment satisfies, to a no-instance; the empty bit
-- string, which encodes no formula, also goes to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    circuitSatDec (f (encodeCNF [])) = true ∧ circuitSatDec (f (encodeCNF [[]])) = false ∧
    circuitSatDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := sat3Dec_polyManyOneRed_circuitSat
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    simp only [sat3Dec, decide_eq_true_eq]
    exact ⟨[], rfl, rfl, fun _ => false, by simp⟩
  · rw [← h]
    simp only [sat3Dec, decide_eq_false_iff_not]
    rintro ⟨φ, he, -, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] (by simp)
  · rw [← h]
    simp only [sat3Dec, decide_eq_false_iff_not]
    rintro ⟨φ, he, -⟩
    simp [encodeCNF] at he

-- CIRCUIT SAT is NP-hard, and with its membership in NP, NP-complete.
example : NPHard circuitSatDec :=
  NPHard.of_polyManyOneRed sat3Dec_npHard sat3Dec_polyManyOneRed_circuitSat

example : NPComplete circuitSatDec :=
  NPComplete.mk circuitSat_mem_NP
    (NPHard.of_polyManyOneRed sat3Dec_npHard sat3Dec_polyManyOneRed_circuitSat)

end CSLibExtTest.Complexity.NPComplete.CircuitSatHardness
