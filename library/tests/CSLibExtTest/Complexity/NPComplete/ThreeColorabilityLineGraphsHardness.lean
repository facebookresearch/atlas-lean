/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec threeColorabilityLineGraphsDec :=
  satDec_polyManyOneRed_threeColorabilityLineGraphs

open BitstringEncoding Cslib.CookLevin

-- A reversed duplicate is malformed, even with a large number of isolates.
example : threeColorabilityLineGraphsDec
    (bitEncode ((2 ^ 60, [(0, 1), (1, 0)]) : ThreeColorabilityLineGraphsInstance)) = false := by
  simp only [threeColorabilityLineGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨h, -⟩, -⟩
  exact (h.2 (0, 1) (by simp)).2.2.2 (by simp)

-- The empty graph and a single edge are line graphs of stars with zero and two edges.
example (n : ℕ) (hn : n = 0 ∨ n = 2) : threeColorabilityLineGraphsDec
    (bitEncode ((n, if n = 0 then [] else [(0, 1)]) : ThreeColorabilityLineGraphsInstance)) =
      true := by
  simp only [threeColorabilityLineGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  let e (i : Fin n) := s((0 : Fin (n + 1)), i.succ)
  let H := SimpleGraph.fromEdgeSet (Set.range e)
  let f (i) : H.edgeSet := ⟨e i, ⟨⟨i, rfl⟩, (Fin.succ_ne_zero i).symm⟩⟩
  have hi : Function.Injective f := fun i j h => by simpa [f, e] using congrArg Subtype.val h
  have hs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hx
    obtain ⟨i, rfl⟩ := hx.1
    exact ⟨i, rfl⟩
  let c := Fin.castLE (show n ≤ 3 by omega)
  refine ⟨⟨?_, n + 1, H, ⟨⟨Equiv.ofBijective f ⟨hi, hs⟩, ?_⟩⟩⟩,
    ⟨SimpleGraph.Coloring.mk c fun {_ _} h he => h.ne (Fin.ext (congrArg (@Fin.val 3) he))⟩⟩
  · rcases hn with rfl | rfl <;> unfold GraphColoring.WellFormed <;> decide
  intro i j
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  change (f i ≠ f j ∧ ∃ v, v ∈ e i ∧ v ∈ e j) ↔ _
  have meet : ∃ v, v ∈ e i ∧ v ∈ e j := ⟨0, by simp [e]⟩
  rw [and_iff_left meet, Ne, hi.eq_iff]
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  rcases hn with rfl | rfl <;> fin_cases i <;> fin_cases j <;> decide

-- Keep the repeated contacts in both signs. The negative clause needs a second variable.
example : ∃ F, MetaMathlibExt.ComplexityTheory.IsPolyTime F ∧
    ∀ j : ℕ, threeColorabilityLineGraphsDec (F (encodeCNF
      [[(0, true), (0, true), (0, true)], [(0, false), (j, false), (j, false)]])) =
        decide (j ≠ 0) := by
  obtain ⟨F, hp, h⟩ := satDec_polyManyOneRed_threeColorabilityLineGraphs
  refine ⟨F, hp, fun j => ?_⟩
  rw [← h, Bool.eq_iff_iff, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF,
    decide_eq_true_eq]
  simp [CNFSat, exists_or]
  exact ⟨by grind, fun hj => ⟨(· == 0), by simp [hj]⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs
