/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFourMaximumLengthBoundedEdgeDisjointPathsFourMemNP

/-! # Tests for NP membership with a four-edge bound -/

namespace CSLibExtTest.MaximumLengthBoundedEdgeDisjointPathsFour

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour

private abbrev cycleGraph : FixedBoundInstance :=
  (5, [(0, 1), (2, 1), (2, 3), (3, 4), (4, 0)], 0, 4, 2)

private lemma cycleGraph_yes : fixedBoundDec 4 (bitEncode cycleGraph) = true := by
  classical
  simp only [fixedBoundDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, by decide, by decide, ?_⟩
  · unfold WellFormed
    decide
  let G := Cslib.Complexity.Karp.edgeGraph 5 cycleGraph.2.1
  have a : G.Adj 0 1 := (SimpleGraph.fromRel_adj _ _ _).mpr (by decide)
  have b : G.Adj 1 2 := (SimpleGraph.fromRel_adj _ _ _).mpr (by decide)
  have c : G.Adj 2 3 := (SimpleGraph.fromRel_adj _ _ _).mpr (by decide)
  have d : G.Adj 3 4 := (SimpleGraph.fromRel_adj _ _ _).mpr (by decide)
  let walk : G.Walk 0 4 := .cons a (.cons b (.cons c (.cons d .nil)))
  have simple : walk.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup
    decide
  have e : G.Adj 0 4 := (SimpleGraph.fromRel_adj _ _ _).mpr (by decide)
  let direct : G.Walk 0 4 := .cons e .nil
  have short : direct.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 4] : List (Fin 5)).Nodup
    decide
  let paths : Fin 2 → G.Path 0 4 := fun i =>
    if i = 0 then ⟨walk, simple⟩ else ⟨direct, short⟩
  have dis : List.Disjoint walk.edges direct.edges := by
    change List.Disjoint ([s(0, 1), s(1, 2), s(2, 3), s(3, 4)] : List (Sym2 (Fin 5))) [s(0, 4)]
    intro z hz h
    rw [List.mem_singleton] at h
    subst z
    exact (by decide : s(0, 4) ∉ ([s(0, 1), s(1, 2), s(2, 3), s(3, 4)] : List (Sym2 (Fin 5)))) hz
  refine ⟨paths, ?_, ?_⟩
  · change ∀ i k : Fin 2, i ≠ k → ∀ z, z ∈ (paths i).val.edges → z ∉ (paths k).val.edges
    intro i k h z hi hk
    have cases' : i = 0 ∧ k = 1 ∨ i = 1 ∧ k = 0 := by omega
    rcases cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact dis hi hk
    · exact dis hk hi
  · change ∀ i : Fin 2, (paths i).val.length ≤ 4
    intro i
    unfold paths
    split
    · exact le_rfl
    · exact (by decide : 1 ≤ 4)

-- A single verifier accepts both paths together and rejects both kinds of invalid input.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode cycleGraph).length ∧
      V (bitEncode cycleGraph, w) = true) ∧
    (∀ i : FixedBoundInstance,
      (¬ WellFormed (withBound i 4) ∨ ¬ EdgeDisjointFeasible (withBound i 4)) →
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode i).length → V (bitEncode i, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval 0 → V ([], w) = false) := by
  obtain ⟨p, V, hp, spec⟩ := maximumLengthBoundedEdgeDisjointPathsFour_mem_NP
  refine ⟨p, V, hp, (spec _).mp cycleGraph_yes, ?_, ?_⟩
  · intro i bad w hw
    rw [← Bool.not_eq_true]
    intro h
    have yes := (spec _).mpr ⟨w, hw, h⟩
    rcases bad with bad | bad <;> simp [fixedBoundDec, bad] at yes
  · intro w hw
    rw [← Bool.not_eq_true]
    intro h
    have yes := (spec []).mpr ⟨w, hw, h⟩
    have empty : bitDecode (α := FixedBoundInstance) [] = none := rfl
    simp [fixedBoundDec, empty] at yes

end CSLibExtTest.MaximumLengthBoundedEdgeDisjointPathsFour
