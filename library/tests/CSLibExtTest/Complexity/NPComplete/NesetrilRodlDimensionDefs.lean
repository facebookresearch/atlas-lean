/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NesetrilRodlDimensionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.NesetrilRodlDimension

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : NesetrilRodlDimensionInstance) :
    nesetrilRodlDimensionDec (bitEncode i) = true ↔
      WellFormed i ∧ NesetrilRodlDimensionFeasible i := by
  simp [nesetrilRodlDimensionDec, bitDecode_bitEncode]

/-- Each vertex of the single edge is coded by its own name in every coordinate: with at least
one coordinate the codes differ everywhere exactly when the vertices differ. -/
private theorem edge_feasible (b : Bool) (K : ℕ) (hK : 0 < K) :
    NesetrilRodlDimensionFeasible ([true, b], [(0, 1)], K) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  refine ⟨fun u _ => u, fun u v h => congrFun h ⟨0, hK⟩, fun u v => ?_⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- The single edge with dimension `1`: the decision problem accepts. -/
example : nesetrilRodlDimensionDec
    (bitEncode (([true, true], [(0, 1)], 1) : NesetrilRodlDimensionInstance)) = true := by
  have hw : WellFormed (([true, true], [(0, 1)], 1) : NesetrilRodlDimensionInstance) := by
    unfold WellFormed; decide
  simp [nesetrilRodlDimensionDec, bitDecode_bitEncode, hw, edge_feasible true 1 one_pos]

/-- With one coordinate, distinct vertices have distinct codes and so would all be adjacent; the
ends of the path `0 - 1 - 2` are not: the well-formed dimension `1` is rejected. -/
example : WellFormed (([true, true, true], [(0, 1), (1, 2)], 1) : NesetrilRodlDimensionInstance) ∧
    nesetrilRodlDimensionDec
      (bitEncode (([true, true, true], [(0, 1), (1, 2)], 1) : NesetrilRodlDimensionInstance)) =
      false := by
  have h : ¬ NesetrilRodlDimensionFeasible
      (([true, true, true], [(0, 1), (1, 2)], 1) : NesetrilRodlDimensionInstance) := by
    rintro ⟨f, hinj, hadj⟩
    have h02 : ∀ k, f 0 k ≠ f 2 k := fun k e => by
      have hf : f 0 = f 2 := funext fun k' => by rw [Subsingleton.elim k' k]; exact e
      exact absurd (hinj hf) (by decide)
    have := (hadj 0 2).mpr h02
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  exact ⟨by unfold WellFormed; decide, by simp [nesetrilRodlDimensionDec, bitDecode_bitEncode, h]⟩

/-- With no coordinate the condition also asks a vertex to be adjacent to itself, so even one
vertex is infeasible. -/
example : ¬ NesetrilRodlDimensionFeasible (([true], [], 0) : NesetrilRodlDimensionInstance) :=
  fun ⟨_, _, hadj⟩ => by
    have := (hadj 0 0).mpr fun k => k.elim0
    exact this.ne rfl

/-- The vertex list must consist of `true` entries: a `false` entry is malformed, although the
coding works. -/
example :
    NesetrilRodlDimensionFeasible (([true, false], [(0, 1)], 1) : NesetrilRodlDimensionInstance) ∧
    ¬ WellFormed (([true, false], [(0, 1)], 1) : NesetrilRodlDimensionInstance) :=
  ⟨edge_feasible false 1 one_pos, by unfold WellFormed; decide⟩

/-- The dimension may not exceed the number of edges, although two coordinates also work. -/
example :
    NesetrilRodlDimensionFeasible (([true, true], [(0, 1)], 2) : NesetrilRodlDimensionInstance) ∧
    ¬ WellFormed (([true, true], [(0, 1)], 2) : NesetrilRodlDimensionInstance) :=
  ⟨edge_feasible true 2 two_pos, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : nesetrilRodlDimensionDec [true] = false := by
  have h : bitDecode (α := NesetrilRodlDimensionInstance) [true] = none := rfl
  simp [nesetrilRodlDimensionDec, h]

end MetaMathlibExt.Complexity.NPComplete.NesetrilRodlDimension
