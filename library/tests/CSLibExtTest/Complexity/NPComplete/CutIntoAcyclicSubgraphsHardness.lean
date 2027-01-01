/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# Tests for the 3SAT reduction to CUT INTO ACYCLIC SUBGRAPHS

As in the tests for `CircuitSatHardness`, check several answers for a single reduction map.
-/

namespace CSLibExtTest.Complexity.NPComplete.CutIntoAcyclicSubgraphsHardness

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphs

example : NPComplete cutIntoAcyclicSubgraphsDec :=
  NPComplete.mk cutIntoAcyclicSubgraphs_mem_NP
    (NPHard.of_polyManyOneRed sat3Dec_npHard sat3Dec_polyManyOneRed_cutIntoAcyclicSubgraphs)

-- Repeating a literal and a clause is allowed. Adding its opposite as a unit clause makes
-- the formula unsatisfiable. The same map also has to reject the empty bit string.
private def copies : Cslib.Logic.LegacyPL.CNFClause := [(7, true), (7, true), (7, true)]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    cutIntoAcyclicSubgraphsDec (f (encodeCNF [copies, copies])) = true ∧
    cutIntoAcyclicSubgraphsDec (f (encodeCNF [copies, copies, [(7, false)]])) = false ∧
    cutIntoAcyclicSubgraphsDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := sat3Dec_polyManyOneRed_cutIntoAcyclicSubgraphs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, sat3Dec, decide_eq_true_eq]
    exact ⟨[copies, copies], rfl, rfl, fun _ => true, by simp [copies]⟩
  · rw [← h, sat3Dec, decide_eq_false_iff_not]
    rintro ⟨φ, he, -, v, hv⟩
    obtain rfl := encodeCNF_injective he
    have hp := hv copies (by simp)
    have hn := hv [(7, false)] (by simp)
    simp [copies] at hp hn
    grind
  · rw [← h, sat3Dec, decide_eq_false_iff_not]
    rintro ⟨φ, he, -⟩
    simp [encodeCNF] at he

end CSLibExtTest.Complexity.NPComplete.CutIntoAcyclicSubgraphsHardness
