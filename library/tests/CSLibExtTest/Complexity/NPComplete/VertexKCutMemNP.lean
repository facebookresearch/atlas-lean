/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.VertexKCutMemNP

/-!
# VERTEX K-CUT NP membership tests

The tests decide the path `0 - 1 - 2` with terminals `0, 2` (a yes-instance, cut at the middle
vertex), the same path with adjacent terminals (a no-instance), instances with a repeated or a
reversed edge (malformed), an instance without vertices and an undecodable bit string, and they
extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.VertexKCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.VertexKCut

-- The path `0 - 1 - 2` with unit weights, the given pairs and the bound `K`.
private abbrev pathInst (pairs : List (ℕ × ℕ)) (K : ℕ) : VertexKCutInstance :=
  (3, [(0, 1), (1, 2)], pairs, [1, 1, 1], K)

private theorem pathInst_adj (pairs : List (ℕ × ℕ)) (K : ℕ) (u v : Fin 3) :
    (Graph (pathInst pairs K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
  SimpleGraph.fromRel_adj _ _ _

-- Removing the middle vertex, of weight `1`, separates `0` from `2`.
private theorem middle_accepted : vertexKCutDec (bitEncode (pathInst [(0, 2)] 1)) = true := by
  have hw : WellFormed (pathInst [(0, 2)] 1) := by unfold WellFormed; decide
  have hf : VertexKCutFeasible (pathInst [(0, 2)] 1) := by
    refine ⟨{1}, by decide, by decide, ?_⟩
    intro p hp hs ht hsC htC hr
    simp only [List.mem_singleton] at hp
    subst hp
    obtain ⟨w⟩ := hr
    obtain ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hd⟩, -, h0, h1⟩ :=
      w.exists_boundary_dart {x | (x : Fin 3) = 0} rfl (by simp)
    simp only [Set.mem_ofPred_eq] at h0 h1
    subst h0
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, pathInst_adj] at hd
    simp only [Set.mem_compl_iff, Finset.coe_singleton, Set.mem_singleton_iff] at hb
    fin_cases b <;> simp_all
  simp [vertexKCutDec, bitDecode_bitEncode, hw, hf]

-- Adjacent terminals are never separated: neither may be removed, and their edge survives.
private theorem adjacent_rejected : vertexKCutDec (bitEncode (pathInst [(0, 1)] 5)) = false := by
  classical
  simp only [vertexKCutDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨C, hC, -, hcut⟩
  have h0 : (0 : Fin 3) ∈ ((C : Set (Fin 3))ᶜ) := fun h => (hC 0 h (0, 1) (by simp)).1 rfl
  have h1 : (1 : Fin 3) ∈ ((C : Set (Fin 3))ᶜ) := fun h => (hC 1 h (0, 1) (by simp)).2 rfl
  apply hcut (0, 1) (by simp) (by decide) (by decide) h0 h1
  have e : ((Graph (pathInst [(0, 1)] 5)).induce ((C : Set (Fin 3))ᶜ)).Adj ⟨0, h0⟩ ⟨1, h1⟩ := by
    simp [SimpleGraph.comap_adj, pathInst_adj]
  exact e.reachable

-- A repeated edge makes the instance malformed.
example : vertexKCutDec (bitEncode
    ((3, [(0, 1), (0, 1)], [(0, 2)], [1, 1, 1], 1) : VertexKCutInstance)) = false := by
  classical
  simp [vertexKCutDec, WellFormed]

-- So does an edge listed in both directions.
example : vertexKCutDec (bitEncode
    ((3, [(0, 1), (1, 0)], [(0, 2)], [1, 1, 1], 1) : VertexKCutInstance)) = false := by
  classical
  simp [vertexKCutDec, WellFormed]

-- An instance without vertices, pairs or weights is feasible: the empty cut has weight `0`.
example : vertexKCutDec (bitEncode ((0, [], [], [], 1) : VertexKCutInstance)) = true := by
  classical
  have hw : WellFormed ((0, [], [], [], 1) : VertexKCutInstance) := by unfold WellFormed; decide
  have hf : VertexKCutFeasible ((0, [], [], [], 1) : VertexKCutInstance) :=
    ⟨∅, by simp, by simp, by simp⟩
  simp [vertexKCutDec, bitDecode_bitEncode, hw, hf]

example : vertexKCutDec [true] = false := by
  have hd : bitDecode (α := VertexKCutInstance) [true] = none := rfl
  simp [vertexKCutDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (pathInst [(0, 2)] 1)).length ∧
      R (bitEncode (pathInst [(0, 2)] 1), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (pathInst [(0, 1)] 5)).length →
      R (bitEncode (pathInst [(0, 1)] 5), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := vertexKCut_mem_NP
  refine ⟨p, R, hR, (h _).mp middle_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (pathInst [(0, 1)] 5), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [adjacent_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.VertexKCutMemNP
