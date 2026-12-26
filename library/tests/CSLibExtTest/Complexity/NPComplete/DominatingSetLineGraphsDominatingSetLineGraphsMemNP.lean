/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetLineGraphsDominatingSetLineGraphsMemNP
import Mathlib.Tactic.FinCases

/-! # Tests for DOMINATING SET on line graphs -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete

example (x : List Bool)
    (h : bitDecode (α := DominatingSet.DominatingSetInstance) x = none) :
    DominatingSetLineGraphs.dominatingSetLineGraphsDec x = false := by
  simp [DominatingSetLineGraphs.dominatingSetLineGraphsDec, h]

example : ¬ DominatingSetLineGraphs.WellFormed (3, [(0, 1), (0, 1)], 1) := by
  simp [DominatingSetLineGraphs.WellFormed, DominatingSet.WellFormed]

example : ¬ DominatingSetLineGraphs.WellFormed (3, [(0, 1)], 0) := by
  simp [DominatingSetLineGraphs.WellFormed]

example : ¬ DominatingSetLineGraphs.WellFormed (3, [(0, 1)], 4) := by
  simp [DominatingSetLineGraphs.WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧ ∀ x, DominatingSetLineGraphs.dominatingSetLineGraphsDec x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) :=
  DominatingSetLineGraphs.dominatingSetLineGraphs_mem_NP

example (i : DominatingSet.DominatingSetInstance)
    (h : DominatingSetLineGraphs.dominatingSetLineGraphsDec (bitEncode i) = true) :
    DominatingSet.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧
      MetaMathlibExt.SimpleGraph.IsLineGraph (DominatingSet.Graph i) ∧
      DominatingSet.DominatingSetFeasible i := by
  classical
  simpa [DominatingSetLineGraphs.dominatingSetLineGraphsDec,
    DominatingSetLineGraphs.WellFormed, and_assoc] using h

example (i : DominatingSet.DominatingSetInstance)
    (h : ¬ MetaMathlibExt.SimpleGraph.IsLineGraph (DominatingSet.Graph i)) :
    DominatingSetLineGraphs.dominatingSetLineGraphsDec (bitEncode i) = false := by
  classical
  simp [DominatingSetLineGraphs.dominatingSetLineGraphsDec,
    DominatingSetLineGraphs.WellFormed, h]

example : DominatingSetLineGraphs.dominatingSetLineGraphsDec
    (bitEncode ((3, [(0, 1), (1, 0)], 1) : DominatingSet.DominatingSetInstance)) = false := by
  classical
  simp [DominatingSetLineGraphs.dominatingSetLineGraphsDec,
    DominatingSetLineGraphs.WellFormed, DominatingSet.WellFormed]

example (hline : MetaMathlibExt.SimpleGraph.IsLineGraph
    (DominatingSet.Graph (3, [(0, 1), (1, 2)], 1))) :
    DominatingSetLineGraphs.dominatingSetLineGraphsDec
      (bitEncode ((3, [(0, 1), (1, 2)], 1) : DominatingSet.DominatingSetInstance)) = true := by
  classical
  have feasible : DominatingSet.DominatingSetFeasible (3, [(0, 1), (1, 2)], 1) := by
    refine ⟨{1}, by decide, ?_⟩
    intro v
    fin_cases v
    · right; exact ⟨1, by decide, by
      simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]⟩
    · left; decide
    · right; exact ⟨1, by decide, by
      simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]⟩
  have well : DominatingSet.WellFormed (3, [(0, 1), (1, 2)], 1) := by
    simp [DominatingSet.WellFormed]
  simp [DominatingSetLineGraphs.dominatingSetLineGraphsDec,
    DominatingSetLineGraphs.WellFormed, well, hline, feasible]

example : ¬ DominatingSetLineGraphs.WellFormed (3, [(1, 1)], 1) := by
  simp [DominatingSetLineGraphs.WellFormed, DominatingSet.WellFormed]

example : ¬ DominatingSetLineGraphs.WellFormed (3, [(0, 3)], 1) := by
  simp [DominatingSetLineGraphs.WellFormed, DominatingSet.WellFormed]

private theorem isolated_rejected : DominatingSetLineGraphs.dominatingSetLineGraphsDec
    (bitEncode ((3, [], 1) : DominatingSet.DominatingSetInstance)) = false := by
  classical
  have infeasible : ¬ DominatingSet.DominatingSetFeasible (3, [], 1) := by
    rintro ⟨S, hsize, hdom⟩
    have all (v : Fin 3) : v ∈ S := by
      simpa [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj] using hdom v
    have hcard : 3 ≤ S.card := by
      have h := Finset.card_le_card (show (Finset.univ : Finset (Fin 3)) ⊆ S from
        fun v _ => all v)
      simpa using h
    change S.card ≤ 1 at hsize
    omega
  simp [DominatingSetLineGraphs.dominatingSetLineGraphsDec, infeasible]

private def testRoot : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}

private def rootEdge (v : Fin 2) : testRoot.edgeSet :=
  if v = 0 then ⟨s(0, 1), by
    change testRoot.Adj 0 1
    simp [testRoot, SimpleGraph.fromEdgeSet_adj]⟩
  else ⟨s(1, 2), by
    change testRoot.Adj 1 2
    simp [testRoot, SimpleGraph.fromEdgeSet_adj]⟩

private theorem edge_is_line : MetaMathlibExt.SimpleGraph.IsLineGraph
    (DominatingSet.Graph (2, [(0, 1)], 1)) := by
  classical
  have inj : Function.Injective rootEdge := by
    intro u v h
    have he := congrArg Subtype.val h
    fin_cases u <;> fin_cases v <;> simp_all [rootEdge]
  have surj : Function.Surjective rootEdge := by
    rintro ⟨z, hz⟩
    rw [testRoot, SimpleGraph.edgeSet_fromEdgeSet] at hz
    have mem : z = s(0, 1) ∨ z = s(1, 2) := by simpa using hz.1
    rcases mem with rfl | rfl
    · exact ⟨0, Subtype.ext (by simp [rootEdge])⟩
    · exact ⟨1, Subtype.ext (by simp [rootEdge])⟩
  let iso : DominatingSet.Graph (2, [(0, 1)], 1) ≃g testRoot.lineGraph := {
    toEquiv := Equiv.ofBijective rootEdge ⟨inj, surj⟩
    map_rel_iff' := by
      intro u v
      change testRoot.lineGraph.Adj (rootEdge u) (rootEdge v) ↔
        (DominatingSet.Graph (2, [(0, 1)], 1)).Adj u v
      fin_cases u <;> fin_cases v <;>
        simp [rootEdge, SimpleGraph.lineGraph_adj_iff_exists, Sym2.mem_iff,
          DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph,
          SimpleGraph.fromRel_adj, or_and_right, exists_or]
  }
  exact ⟨3, testRoot, ⟨iso⟩⟩

private theorem edge_accepted : DominatingSetLineGraphs.dominatingSetLineGraphsDec
    (bitEncode ((2, [(0, 1)], 1) : DominatingSet.DominatingSetInstance)) = true := by
  classical
  have feasible : DominatingSet.DominatingSetFeasible (2, [(0, 1)], 1) := by
    refine ⟨{0}, by decide, ?_⟩
    intro v
    fin_cases v
    · left; decide
    · right; exact ⟨0, by decide, by
      simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]⟩
  have well : DominatingSet.WellFormed (2, [(0, 1)], 1) := by
    simp [DominatingSet.WellFormed]
  rw [DominatingSetLineGraphs.dominatingSetLineGraphsDec, bitDecode_bitEncode]
  apply decide_eq_true
  exact ⟨⟨well, by decide, by decide, edge_is_line⟩, feasible⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((2, [(0, 1)], 1) : DominatingSet.DominatingSetInstance)).length ∧
      R (bitEncode ((2, [(0, 1)], 1) : DominatingSet.DominatingSetInstance), w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval
      (bitEncode ((3, [], 1) : DominatingSet.DominatingSetInstance)).length →
      R (bitEncode ((3, [], 1) : DominatingSet.DominatingSetInstance), w) = false) := by
  obtain ⟨p, R, hR, spec⟩ := DominatingSetLineGraphs.dominatingSetLineGraphs_mem_NP
  refine ⟨p, R, hR, (spec _).mp edge_accepted, fun w hw => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hy := (spec _).mpr ⟨w, hw, h⟩
  rw [isolated_rejected] at hy
  contradiction
