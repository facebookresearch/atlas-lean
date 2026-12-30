/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclicHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to DIRECTED STEINER TREE in planar acyclic graphs

Every map that realises the reduction accepts the codes of satisfiable formulas and rejects the
codes of unsatisfiable formulas and the inputs that are no codes. The formulas cover the empty
conjunction, the empty clause, single literals, two variables that must differ, and contradictions
that need both literals of a variable.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclicHardness

open MetaMathlibExt.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclic
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary

example : PolyManyOneRed satDec directedSteinerTreePlanarAcyclicDec :=
  satDec_polyManyOneRed_directedSteinerTreePlanarAcyclic

-- The reduction carries the hardness of SAT over to the target.
example : NPHard directedSteinerTreePlanarAcyclicDec := fun L hL =>
  PolyManyOneRed.trans (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL)
    satDec_polyManyOneRed_directedSteinerTreePlanarAcyclic

/-- A map that preserves the decision answers on the code of a formula as the formula does. -/
private theorem image_iff {f : List Bool → List Bool}
    (hf : ∀ x, satDec x = directedSteinerTreePlanarAcyclicDec (f x)) (φ : CNF) :
    directedSteinerTreePlanarAcyclicDec (f (encodeCNF φ)) = true ↔ CNFSat φ := by
  rw [← hf, satDec_encodeCNF]

-- Satisfiable: the empty conjunction, `x₀`, `¬x₀`, and `(x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁)`.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    directedSteinerTreePlanarAcyclicDec (f (encodeCNF [])) = true ∧
    directedSteinerTreePlanarAcyclicDec (f (encodeCNF [[(0, true)]])) = true ∧
    directedSteinerTreePlanarAcyclicDec (f (encodeCNF [[(0, false)]])) = true ∧
    directedSteinerTreePlanarAcyclicDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false), (1, false)]])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_directedSteinerTreePlanarAcyclic
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩ <;> rw [image_iff h]
  · exact ⟨fun _ => true, by simp⟩
  · exact ⟨fun _ => true, by simp⟩
  · exact ⟨fun _ => false, by simp⟩
  · exact ⟨fun i => i == 0, by simp⟩

-- Unsatisfiable: the empty clause, `x₀ ∧ ¬x₀`, and the four clauses on two variables. The input
-- `[]` is no code of a formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    directedSteinerTreePlanarAcyclicDec (f (encodeCNF [[]])) = false ∧
    directedSteinerTreePlanarAcyclicDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    directedSteinerTreePlanarAcyclicDec (f (encodeCNF [[(0, true), (1, true)],
      [(0, true), (1, false)], [(0, false), (1, true)], [(0, false), (1, false)]])) = false ∧
    directedSteinerTreePlanarAcyclicDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_directedSteinerTreePlanarAcyclic
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff, ne_eq, image_iff h]
    simp [CNFSat]
  · rw [Bool.eq_false_iff, ne_eq, image_iff h]
    simp [CNFSat]
  · rw [Bool.eq_false_iff, ne_eq, image_iff h]
    rintro ⟨v, hv⟩
    cases h₀ : v 0 <;> cases h₁ : v 1 <;> simp [exists_or, h₀, h₁] at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.DirectedSteinerTreePlanarAcyclicHardness
