/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCompletionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SimpleGraph SimpleGraph.Walk

/-- The triangle on vertices `0, 1, 2`, with bound `1`. -/
private abbrev triangle : HamiltonianCompletionInstance :=
  ([0, 1, 2], [(0, 1), (1, 2), (2, 0)], 1)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCompletionInstance) :
    hamiltonianCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCompletionFeasible i := by
  simp [hamiltonianCompletionDec, bitDecode_bitEncode]

/-- The graph reads every listed pair in both directions. -/
example : (Graph triangle).Adj 1 0 ∧ ¬ (Graph triangle).Adj 0 0 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle is already Hamiltonian: `H = G` adds no edge. -/
private theorem triangle_feasible : HamiltonianCompletionFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨Graph triangle, le_rfl, by simp, 0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩
  rw [isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one, cons_isCycle_iff]
  refine ⟨⟨?_, ?_⟩, fun a => ?_⟩
  · simp [cons_isPath_iff]
  · simp [edges]
  · fin_cases a <;> simp [Walk.support]

/-- One vertex has no Hamiltonian cycle: a cycle needs an edge, and a simple graph on one vertex
has none. -/
private theorem single_infeasible : ¬ HamiltonianCompletionFeasible ([0], [], 1) := by
  rintro ⟨H, -, -, v, p, hp⟩
  cases p with
  | nil => exact hp.isCycle.ne_nil rfl
  | cons h _ => exact H.ne_of_adj h (Subsingleton.elim (α := Fin 1) _ _)

/-- The decision problem accepts the encoding of the triangle. -/
example : hamiltonianCompletionDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by unfold WellFormed; decide
  simp [hamiltonianCompletionDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- It rejects the encoding of the well-formed one-vertex instance. -/
example : WellFormed (([0], [], 1) : HamiltonianCompletionInstance) ∧
    hamiltonianCompletionDec (bitEncode (([0], [], 1) : HamiltonianCompletionInstance)) =
      false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [hamiltonianCompletionDec, bitDecode_bitEncode, single_infeasible]

/-- Malformed but feasible: the bound `4` exceeds the three vertices, yet the triangle meets it;
the decision problem rejects the instance only through `WellFormed`. -/
example : HamiltonianCompletionFeasible ([0, 1, 2], [(0, 1), (1, 2), (2, 0)], 4) ∧
    hamiltonianCompletionDec
      (bitEncode (([0, 1, 2], [(0, 1), (1, 2), (2, 0)], 4) : HamiltonianCompletionInstance)) =
        false := by
  have hw : ¬ WellFormed
      (([0, 1, 2], [(0, 1), (1, 2), (2, 0)], 4) : HamiltonianCompletionInstance) := by
    unfold WellFormed; decide
  obtain ⟨H, hle, hcard, v, p, hp⟩ := triangle_feasible
  exact ⟨⟨H, hle, hcard.trans (by decide), v, p, hp⟩,
    by simp [hamiltonianCompletionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: vertex names out of order, an edge listed in both orientations, a self-loop, or
the bound `0`. -/
example : ¬ WellFormed (([1, 0], [], 1) : HamiltonianCompletionInstance) ∧
    ¬ WellFormed (([0, 1], [(0, 1), (1, 0)], 1) : HamiltonianCompletionInstance) ∧
    ¬ WellFormed (([0, 1], [(0, 0)], 1) : HamiltonianCompletionInstance) ∧
    ¬ WellFormed (([0, 1], [], 0) : HamiltonianCompletionInstance) :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd (h.2.1.2 (0, 1) (by decide)).2.2.2 (by decide),
    fun h => absurd (h.2.1.2 (0, 0) (by decide)).2.2.1 (by decide),
    fun h => absurd h.2.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCompletionDec [true] = false := by
  have h : bitDecode (α := HamiltonianCompletionInstance) [true] = none := rfl
  simp [hamiltonianCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCompletion
