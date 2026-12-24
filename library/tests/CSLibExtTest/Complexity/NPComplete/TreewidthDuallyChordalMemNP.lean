/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import Mathlib.Tactic.FinCases

import all CSLibExt.Complexity.NPComplete.DuallyChordalDefs
import all CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalDefs

/-!
# Tests for TREEWIDTH on dually chordal graphs

Check the empty graph, isolated vertices, the width bound on an edge, the graph-class restriction
on a four-cycle, malformed input and the verifier supplied by NP membership.
-/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthDuallyChordalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal

private theorem oneBag {n K : ℕ} {E : List (ℕ × ℕ)} (h : n ≤ K + 1) :
    TreewidthFeasible (n, E, K) := by
  refine ⟨1, ⊥, fun _ => Finset.univ, ⟨SimpleGraph.IsTree.of_subsingleton,
    fun v => ⟨0, Finset.mem_univ _⟩, fun a b _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩,
    ?_⟩, fun _ => by simpa using h⟩
  intro v
  let : Nonempty {x : Fin 1 | v ∈ (Finset.univ : Finset (Fin n))} := ⟨⟨0, by simp⟩⟩
  exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩

-- Width zero suffices for every binary vertex count, including zero.
private theorem edgeless (n : ℕ) :
    treewidthDuallyChordalDec (bitEncode ((n, [], 0) : TreewidthInstance)) = true := by
  simp only [treewidthDuallyChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed], Equiv.refl _, fun i => ⟨i, le_rfl, Or.inl rfl, ?_⟩⟩, ?_⟩
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    exact fun _ _ h₁ _ _ h₂ => h₂.trans h₁
  · refine treewidthAtMost_of_rankedBags (fun _ => 0) (fun _ => ∅) (by simp) ?_
      (fun _ => Or.inl rfl)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- The edge fits in one bag at width one.
example : treewidthDuallyChordalDec (bitEncode ((2, [(0, 1)], 1) : TreewidthInstance)) = true := by
  simp only [treewidthDuallyChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed], Equiv.refl _, fun i => ⟨i, le_rfl, Or.inl rfl, ?_⟩⟩,
    oneBag (by decide)⟩
  intro k _ _ l _ _
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Equiv.refl_apply]
  fin_cases i <;> fin_cases l <;> decide

-- Both endpoints must occur together in some bag.
private theorem edge_not_zero :
    treewidthDuallyChordalDec (bitEncode ((2, [(0, 1)], 0) : TreewidthInstance)) = false := by
  classical
  simp only [treewidthDuallyChordalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, N, T, B, ⟨-, -, edges, -⟩, size⟩
  obtain ⟨i, ha, hb⟩ := edges 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have eq := Finset.card_le_one.mp (size i) _ ha _ hb
  exact absurd eq (by decide)

-- No vertex of a four-cycle has a maximum neighbour in the full graph.
example : treewidthDuallyChordalDec
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0)], 4) : TreewidthInstance)) = false := by
  simp only [treewidthDuallyChordalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, σ, h⟩, -⟩
  obtain ⟨j, -, -, hj⟩ := h 0
  let G := Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (3, 0)]
  have obstruction : ∀ a b : Fin 4, ∃ c d : Fin 4, (c = a ∨ G.Adj a c) ∧
      (d = c ∨ G.Adj c d) ∧ d ≠ b ∧ ¬G.Adj b d := by
    simp only [G, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    intro a b
    refine ⟨if a = b then a + 1 else a, b + 2, ?_⟩
    fin_cases a <;> fin_cases b <;> decide
  obtain ⟨c, d, hc, hd, ne, nadj⟩ := obstruction (σ 0) (σ j)
  have bad := hj (σ.symm c) (Fin.zero_le _) (by simpa [G, Graph, Equiv.symm_apply_eq] using hc)
    (σ.symm d) (Fin.zero_le _) (by simpa [G, Graph] using hd)
  exact (not_or.mpr ⟨ne, nadj⟩) (by simpa [G, Graph, Equiv.symm_apply_eq] using bad)

example : treewidthDuallyChordalDec (bitEncode ((2, [(1, 0), (0, 1)], 2) : TreewidthInstance)) =
    false := by
  classical
  simp [treewidthDuallyChordalDec, DuallyChordalWellFormed, WellFormed]

example : treewidthDuallyChordalDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthDuallyChordalDec, h]

-- One verifier works for every binary vertex count and rejects the edge at width zero.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ n : ℕ, ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((n, [], 0) : TreewidthInstance)).length ∧
        V (bitEncode ((n, [], 0) : TreewidthInstance), w) = true) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval (bitEncode ((2, [(0, 1)], 0) : TreewidthInstance)).length ∧
      V (bitEncode ((2, [(0, 1)], 0) : TreewidthInstance), w) = true := by
  obtain ⟨p, V, hp, spec⟩ := treewidthDuallyChordal_mem_NP
  exact ⟨p, V, hp, fun n => (spec _).mp (edgeless n), fun h =>
    Bool.false_ne_true (edge_not_zero.symm.trans ((spec _).mpr h))⟩

end CSLibExtTest.Complexity.NPComplete.TreewidthDuallyChordalMemNP
