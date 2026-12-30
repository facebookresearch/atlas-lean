/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphsMemNP
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Tests for PATHWIDTH on distance-hereditary graphs -/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthDistanceHereditaryGraphsMemNP

open SimpleGraph MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphs
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (Graph PathwidthChordalGraphsInstance)

private abbrev triangle : PathwidthChordalGraphsInstance := (3, [(0, 1), (1, 2), (2, 0)], 2)
private abbrev pentagon : PathwidthChordalGraphsInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 4)

/-- A triangle is admissible despite not being bipartite, and a single bag suffices. -/
private theorem triangle_yes : pathwidthDistanceHereditaryGraphsDec (bitEncode triangle) := by
  simp only [pathwidthDistanceHereditaryGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold triangle; decide, ?_, by decide⟩, 1, fun _ => Finset.univ, ?_, ?_⟩
  · intro S _ u v
    by_cases h : u = v
    · subst v; simp
    have adj : ∀ a b : Fin 3, a ≠ b → (Graph triangle).Adj a b := by
      change ∀ a b : Fin 3, a ≠ b → a ≠ b ∧
        ((a.val, b.val) ∈ triangle.2.1 ∨ (b.val, a.val) ∈ triangle.2.1)
      decide
    have huv := adj u.val v.val (mt Subtype.ext h)
    exact (dist_eq_one_iff_adj.mpr (induce_adj.mpr huv)).trans (dist_eq_one_iff_adj.mpr huv).symm
  · simp [MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs.IsPathDecomposition]
  · decide

/-- Deleting vertex `4` destroys the only two-step path from `0` to `3`. -/
private theorem pentagon_no : ¬pathwidthDistanceHereditaryGraphsDec (bitEncode pentagon) := by
  simp only [pathwidthDistanceHereditaryGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨⟨-, h, -⟩, -⟩
  let G : SimpleGraph (Fin 5) := Graph pentagon
  change IsDistanceHereditary G at h
  let _ : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧
    ((u.val, v.val) ∈ pentagon.2.1 ∨ (v.val, u.val) ∈ pentagon.2.1)))
  let S : Set (Fin 5) := ({0, 1} ∪ {1, 2}) ∪ {2, 3}
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h23 : G.Adj 2 3 := by decide
  have hc : (G.induce S).Connected := induce_union_connected
    (induce_union_connected (induce_pair_connected_of_adj h01).preconnected
      (induce_pair_connected_of_adj h12).preconnected ⟨1, by simp⟩).preconnected
    (induce_pair_connected_of_adj h23).preconnected ⟨2, by simp⟩
  let a : S := ⟨0, by simp [S]⟩
  let b : S := ⟨3, by simp [S]⟩
  have hd : G.edist 0 3 = 2 := edist_eq_two_iff.mpr
    ⟨by decide, by decide, 4, G.mem_commonNeighbors.mpr ⟨by decide, by decide⟩⟩
  have he : (G.induce S).edist a b = 2 := by
    rw [← (hc.preconnected a b).coe_dist_eq_edist, h S hc a b]
    change ((G.dist 0 3 : ℕ) : ℕ∞) = 2
    simp [dist, hd]
  obtain ⟨v, hv⟩ := (edist_eq_two_iff.mp he).2.2
  have only : ∀ v : Fin 5, G.Adj 0 v → G.Adj 3 v → v = 4 := by decide
  have hv4 := only v.val ((G.induce S).mem_commonNeighbors.mp hv).1
    ((G.induce S).mem_commonNeighbors.mp hv).2
  exact (show (4 : Fin 5) ∉ S by simp [S]) (hv4 ▸ v.property)

/-- The same polynomial-time verifier admits a bounded witness for the triangle and rejects
all bounded witnesses for the five-cycle, even with a width bound that allows a single bag. -/
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime V ∧
    (∀ x, pathwidthDistanceHereditaryGraphsDec x ↔ ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ V (x, w)) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧ V (bitEncode triangle, w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode pentagon).length →
      ¬V (bitEncode pentagon, w) := by
  obtain ⟨p, V, hV, spec⟩ := pathwidthDistanceHereditaryGraphs_mem_NP
  exact ⟨p, V, hV, spec, (spec _).mp triangle_yes, fun w hw hv =>
    pentagon_no ((spec _).mpr ⟨w, hw, hv⟩)⟩

/-- The input must decode even if the empty graph needs no bags. -/
example : pathwidthDistanceHereditaryGraphsDec [] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.PathwidthDistanceHereditaryGraphsMemNP
