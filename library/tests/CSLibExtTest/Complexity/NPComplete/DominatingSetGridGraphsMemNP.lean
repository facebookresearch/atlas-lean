/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetGridGraphsMemNP
import Mathlib.Tactic.FinCases

/-! # Tests for DOMINATING SET on grid graphs -/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetGridGraphs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open DominatingSetGridGraphs

-- Three consecutive sites at x = -1, 0, 1. The middle vertex dominates both neighbours.
private abbrev path : DominatingSetGridGraphsInstance :=
  ([((0, 1), (0, 0)), ((2, 2), (0, 0)), ((1, 0), (0, 0))], 1)

private theorem path_yes : dominatingSetGridGraphsDec (bitEncode path) = true := by
  simp only [dominatingSetGridGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, ({1} : Finset (Fin 3)), ?_, ?_⟩
  · unfold WellFormed GridGraphHamiltonianCircuit.WellFormed
    decide
  · decide
  · change ∀ v : Fin 3, v ∈ ({1} : Finset (Fin 3)) ∨ ∃ u ∈ ({1} : Finset (Fin 3)),
      (DominatingSet.Graph (toDominatingSetInstance path)).Adj u v
    simp only [Finset.mem_singleton, exists_eq_left]
    intro v
    fin_cases v <;> simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph,
      toDominatingSetInstance, path] <;> decide

-- Two different representations of the same site do not form a valid grid graph.
private abbrev duplicate : DominatingSetGridGraphsInstance :=
  ([((0, 1), (0, 0)), ((1, 2), (2, 2))], 2)

private theorem duplicate_no : dominatingSetGridGraphsDec (bitEncode duplicate) = false := by
  have h : ¬WellFormed duplicate := by
    unfold WellFormed GridGraphHamiltonianCircuit.WellFormed
    decide
  simp [dominatingSetGridGraphsDec, bitDecode_bitEncode, h]

-- Diagonal points have no edge, so a single vertex cannot dominate both.
private abbrev diagonal : DominatingSetGridGraphsInstance :=
  ([((0, 0), (0, 0)), ((1, 0), (1, 0))], 1)

example : dominatingSetGridGraphsDec (bitEncode diagonal) = false := by
  simp only [dominatingSetGridGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hcard, hdom⟩
  have hempty : (toDominatingSetInstance diagonal).2.1 = [] := by decide
  have hall : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    rcases hdom i with hi | ⟨j, -, hji⟩
    · exact hi
    · simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph, hempty] at hji
  rw [hall] at hcard
  exact (by decide : ¬(Finset.univ : Finset (Fin 2)).card ≤ 1) hcard

example : dominatingSetGridGraphsDec [true] = false := rfl

example : dominatingSetGridGraphsDec (bitEncode (path.1, 0)) = false := by
  simp [dominatingSetGridGraphsDec, bitDecode_bitEncode, WellFormed]

-- A single polynomial verifier distinguishes the positive case from the malformed one.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w) = true) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval (bitEncode duplicate).length ∧
      R (bitEncode duplicate, w) = true := by
  obtain ⟨p, R, hR, h⟩ := dominatingSetGridGraphs_mem_NP
  exact ⟨p, R, hR, (h _).mp path_yes, fun hw => Bool.false_ne_true (duplicate_no.symm.trans
    ((h _).mpr hw))⟩

end CSLibExtTest.Complexity.NPComplete.DominatingSetGridGraphs
