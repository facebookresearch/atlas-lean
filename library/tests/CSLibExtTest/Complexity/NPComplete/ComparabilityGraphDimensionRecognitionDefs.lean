/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognitionDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (d : ℕ) (i : ComparabilityGraphDimensionRecognitionInstance) :
    comparabilityGraphDimensionRecognitionDec d (bitEncode i) = true ↔
      WellFormed i ∧ ComparabilityGraphDimensionRecognitionFeasible d i := by
  simp [comparabilityGraphDimensionRecognitionDec, bitDecode_bitEncode]

/-- The order `<` on two vertices is a strict order. -/
private theorem lt_isStrictOrder : IsStrictOrder (Fin 2) (· < ·) :=
  { irrefl := fun a => lt_irrefl a, trans := fun _ _ _ => lt_trans }

/-- The edge `0 — 1` is the comparability graph of the chain `0 < 1`, of dimension `1`. -/
private theorem edge_feasible :
    ComparabilityGraphDimensionRecognitionFeasible 1 (2, [(0, 1)]) :=
  ⟨(· < ·), lt_isStrictOrder, fun u v => by
    fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph],
    1, le_rfl, fun _ => Equiv.refl _, fun u v => by simp⟩

/-- Two vertices without an edge are an antichain, which needs two linear extensions: no
single ordering leaves both vertices incomparable. -/
private theorem antichain_infeasible :
    ¬ ComparabilityGraphDimensionRecognitionFeasible 1 (2, []) := by
  rintro ⟨r, hr, hadj, k, hk, σ, hσ⟩
  have hnone : ∀ u v, ¬ r u v := fun u v h => by
    have := (hadj u v).2 (.inl h)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  rcases Nat.lt_or_ge k 1 with h0 | h1
  · obtain rfl : k = 0 := by omega
    exact hnone 0 0 ((hσ 0 0).2 fun j => j.elim0)
  · obtain rfl : k = 1 := by omega
    have hne : σ 0 0 ≠ σ 0 1 := fun h => absurd ((σ 0).injective h) (by decide)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hnone 0 1 ((hσ 0 1).2 fun j => by rwa [Subsingleton.elim j 0])
    · exact hnone 1 0 ((hσ 1 0).2 fun j => by rwa [Subsingleton.elim j 0])

/-- With dimension `2` the antichain is allowed: the orders `0 < 1` and `1 < 0` agree on no
pair. -/
example : ComparabilityGraphDimensionRecognitionFeasible 2 (2, []) := by
  refine ⟨fun _ _ => False, { irrefl := fun _ h => h, trans := fun _ _ _ h => h.elim },
    fun u v => by simp [Graph, Cslib.Complexity.Karp.edgeGraph], 2, le_rfl,
    ![Equiv.refl _, Equiv.swap 0 1], fun u v => ?_⟩
  simp only [false_iff, not_forall, not_lt]
  fin_cases u <;> fin_cases v
  · exact ⟨0, le_rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, le_rfl⟩

/-- The decision problem accepts the edge with dimension bound `1`. -/
example : comparabilityGraphDimensionRecognitionDec 1
    (bitEncode ((2, [(0, 1)]) : ComparabilityGraphDimensionRecognitionInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)]) : ComparabilityGraphDimensionRecognitionInstance) := by
    unfold WellFormed; decide
  simp [comparabilityGraphDimensionRecognitionDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the well-formed antichain with dimension bound `1`. -/
example : WellFormed ((2, []) : ComparabilityGraphDimensionRecognitionInstance) ∧
    comparabilityGraphDimensionRecognitionDec 1
      (bitEncode ((2, []) : ComparabilityGraphDimensionRecognitionInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [comparabilityGraphDimensionRecognitionDec, bitDecode_bitEncode, antichain_infeasible]⟩

/-- Malformed but feasible: the edge listed twice has the same graph, the chain's comparability
graph; the decision problem rejects the instance only through `WellFormed`. -/
example : ComparabilityGraphDimensionRecognitionFeasible 1 (2, [(0, 1), (0, 1)]) ∧
    comparabilityGraphDimensionRecognitionDec 1 (bitEncode ((2, [(0, 1), (0, 1)]) :
      ComparabilityGraphDimensionRecognitionInstance)) = false := by
  have hw : ¬ WellFormed
      ((2, [(0, 1), (0, 1)]) : ComparabilityGraphDimensionRecognitionInstance) := by
    unfold WellFormed; decide
  have hg : Graph (2, [(0, 1), (0, 1)]) = Graph (2, [(0, 1)]) := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨?_, by simp [comparabilityGraphDimensionRecognitionDec, bitDecode_bitEncode, hw]⟩
  unfold ComparabilityGraphDimensionRecognitionFeasible
  rw [hg]
  exact edge_feasible

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (d : ℕ) : comparabilityGraphDimensionRecognitionDec d [true] = false := by
  have h : bitDecode (α := ComparabilityGraphDimensionRecognitionInstance) [true] = none := rfl
  simp [comparabilityGraphDimensionRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition
