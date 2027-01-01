/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarMemNP
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar

/-!
# Tests for PARTITION INTO CLIQUES on planar cubic graphs in NP

Some verifier for the problem accepts the complete graph on four vertices with the bound `1` for a
short certificate. It accepts no short certificate for the same graph with the bound `5`, which
exceeds the number of vertices, for the graph without vertices, which admits no bound, for the
triangle, which is planar and a clique but not cubic, or for a bit string that encodes no instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open CompleteGraphFour (k4Graph_isPlanar triangle_isPlanar)
open PartitionIntoCliques
open PartitionIntoCliquesCubicPlanar
  (partitionIntoCliquesCubicPlanarDec partitionIntoCliquesCubicPlanar_mem_NP)

private abbrev k4 (K : ℕ) : PartitionIntoCliquesInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], K)

private abbrev noVertices : PartitionIntoCliquesInstance := (0, [], 0)

private abbrev triangle : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2), (0, 2)], 1)

private theorem dec_iff (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesCubicPlanarDec (bitEncode i) = true ↔
      PartitionIntoCliquesCubicPlanar.WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesCubicPlanarDec]

/-- Distinct vertices of `K₄` and of the triangle are adjacent. -/
private theorem adj {i : PartitionIntoCliquesInstance} (hi : i ∈ [k4 1, triangle])
    (u v : Fin i.1) (huv : u ≠ v) : (Graph i).Adj u v := by
  refine ⟨huv, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> revert u v <;> decide

open Classical in
private theorem degree {i : PartitionIntoCliquesInstance} (hi : i ∈ [k4 1, triangle])
    (v : Fin i.1) : (Graph i).degree v = i.1 - 1 := by
  simpa using ((Graph i).degree_eq_card_sub_one v).mpr fun u huv => adj hi v u huv

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (k4 1)).length ∧
      V (bitEncode (k4 1), w) = true) ∧
    ∀ x ∈ [bitEncode (k4 5), bitEncode noVertices, bitEncode triangle, [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hV, hv⟩ := partitionIntoCliquesCubicPlanar_mem_NP
  refine ⟨p, V, hV, (hv _).mp ((dec_iff _).mpr ?_), fun x hx w hw =>
    Bool.eq_false_iff.mpr fun h => ?_⟩
  · exact ⟨⟨by unfold WellFormed; decide, k4Graph_isPlanar, degree (by simp)⟩,
      1, le_rfl, fun _ => 0, fun _ u _ v _ huv => adj (by simp) u v huv⟩
  · have hy := (hv x).mpr ⟨w, hw, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact absurd ((dec_iff _).mp hy).1.1.2.2 (by decide)
    · exact absurd ((dec_iff _).mp hy).1.1.2.1 (by decide)
    · exact absurd ((degree (by simp) 0).symm.trans (((dec_iff _).mp hy).1.2.2 0)) (by decide)
    · exact Bool.false_ne_true hy

-- The triangle fails only the condition on the degrees.
example : WellFormed triangle ∧ (Graph triangle).IsPlanar ∧ PartitionIntoCliquesFeasible triangle :=
  ⟨by unfold WellFormed; decide, triangle_isPlanar,
    1, le_rfl, fun _ => 0, fun _ u _ v _ huv => adj (by simp) u v huv⟩

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarMemNP
