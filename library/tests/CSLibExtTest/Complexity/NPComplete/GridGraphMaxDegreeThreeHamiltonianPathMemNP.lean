/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPathMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Tests for HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 in NP

The examples below test:
1. the membership theorem `gridGraphMaxDegreeThreeHamiltonianPath_mem_NP`,
2. acceptance of a single-vertex grid graph with negative coordinates,
3. acceptance of a 3-vertex L-shaped grid path of maximum degree 2,
4. rejection of a 5-vertex degree-4 star (violates the degree bound),
5. rejection of a well-formed 2-vertex disconnected grid graph (no Hamiltonian path),
6. rejection of the empty vertex list (violates nonemptiness),
7. rejection of a duplicate site written with distinct signed-coordinate pairs `(a, b)`,
8. acceptance of a noncanonical binary encoding of a valid single-vertex instance,
9. rejection of a malformed bitstring `[true]`, and
10. witness existence and nonexistence for the polynomial-time verifier given by
    `gridGraphMaxDegreeThreeHamiltonianPath_mem_NP` on accepted and rejected inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPathMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open GridGraphHamiltonianCircuit (GridGraphHamiltonianCircuitInstance site)
open HamiltonianPathUndirected (HamiltonianPathUndirectedFeasible)
open GridGraphMaxDegreeThreeHamiltonianPath

private abbrev pt (x₁ x₂ y₁ y₂ : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := ((x₁, x₂), (y₁, y₂))

-- 1. Membership in NP.
example : gridGraphMaxDegreeThreeHamiltonianPathDec ∈ Cslib.Complexity.NP :=
  gridGraphMaxDegreeThreeHamiltonianPath_mem_NP

-- 2. Single-vertex grid graph `(-1, 0)`.
private abbrev singlePt : GridGraphHamiltonianCircuitInstance := [pt 1 2 3 3]

private theorem singlePt_yes :
    gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode singlePt) = true := by
  classical
  simp only [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [GridGraphHamiltonianCircuit.WellFormed, singlePt]
  · unfold HamiltonianPathUndirected.WellFormed
    decide
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp [singlePt])
  · refine ⟨[⟨0, by decide⟩], by simp, by simp [singlePt], ?_, ?_⟩
    · intro v
      fin_cases v
      simp
    · intro j hj
      simp at hj

example : gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode singlePt) = true := singlePt_yes

-- 3. 3-vertex L-shaped grid path `(0, 0) - (1, 0) - (1, 1)`.
private abbrev lPath : GridGraphHamiltonianCircuitInstance :=
  [pt 0 0 0 0, pt 1 0 0 0, pt 1 0 1 0]

private theorem lPath_yes :
    gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode lPath) = true := by
  classical
  simp only [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [GridGraphHamiltonianCircuit.WellFormed, lPath, List.map_cons, List.map_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h
    · have := congr_fun h 0; simp [site] at this
    · have := congr_fun h 0; simp [site] at this
    · have := congr_fun h 1; simp [site] at this
  · unfold HamiltonianPathUndirected.WellFormed
    decide
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp [lPath])
  · refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩],
      by decide, by simp [lPath], ?_, ?_⟩
    · intro v
      fin_cases v <;> simp
    · intro j hj
      have hj' : j < 2 := by simp at hj; omega
      interval_cases j
      · change (HamiltonianPathUndirected.Graph
            (lPath.length, GridGraphHamiltonianCircuit.gridEdges lPath)).Adj
          ⟨0, by decide⟩ ⟨1, by decide⟩
        simp [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
          GridGraphHamiltonianCircuit.gridEdges, lPath, site, pt,
          StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
      · change (HamiltonianPathUndirected.Graph
            (lPath.length, GridGraphHamiltonianCircuit.gridEdges lPath)).Adj
          ⟨1, by decide⟩ ⟨2, by decide⟩
        simp [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
          GridGraphHamiltonianCircuit.gridEdges, lPath, site, pt,
          StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]

example : gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode lPath) = true := lPath_yes

-- 4. 5-vertex degree-4 star: center `(0, 0)` has degree 4 > 3.
private abbrev degFourStar : GridGraphHamiltonianCircuitInstance :=
  [pt 0 0 0 0, pt 1 0 0 0, pt 0 1 0 0, pt 0 0 1 0, pt 0 0 0 1]

private theorem degFourStar_no :
    gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode degFourStar) = false := by
  classical
  simp only [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode, decide_eq_false_iff_not,
    not_and]
  intro hw _
  let v0 : Fin degFourStar.length := ⟨0, by decide⟩
  let v1 : Fin degFourStar.length := ⟨1, by decide⟩
  let v2 : Fin degFourStar.length := ⟨2, by decide⟩
  let v3 : Fin degFourStar.length := ⟨3, by decide⟩
  let v4 : Fin degFourStar.length := ⟨4, by decide⟩
  have hdeg := hw.2.2 v0
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  have hsub : ({v1, v2, v3, v4} : Finset (Fin degFourStar.length)) ⊆
      (HamiltonianPathUndirected.Graph
        (degFourStar.length, GridGraphHamiltonianCircuit.gridEdges degFourStar)).neighborFinset v0 := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;>
      simp [v0, v1, v2, v3, v4, HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
        GridGraphHamiltonianCircuit.gridEdges, degFourStar, site, pt,
        StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
  have hcard := Finset.card_le_card hsub
  have h4 : ({v1, v2, v3, v4} : Finset (Fin degFourStar.length)).card = 4 := by
    decide
  omega

example : gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode degFourStar) = false :=
  degFourStar_no

-- 5. Well-formed 2-vertex disconnected grid graph `(0, 0)` and `(2, 0)`.
private abbrev disconnectedTwo : GridGraphHamiltonianCircuitInstance :=
  [pt 0 0 0 0, pt 2 0 0 0]

private theorem disconnectedTwo_no :
    gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode disconnectedTwo) = false := by
  classical
  simp only [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode, decide_eq_false_iff_not,
    not_and]
  intro _ hf
  obtain ⟨path, -, hlen, -, hadj⟩ := hf
  have h0 : 0 + 1 < path.length := by
    rw [hlen]
    decide
  have h := hadj 0 h0
  revert h
  generalize path[0] = u
  generalize path[1] = v
  fin_cases u <;> fin_cases v <;>
    simp [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      GridGraphHamiltonianCircuit.gridEdges, disconnectedTwo, site, pt,
      StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]

example : gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode disconnectedTwo) = false :=
  disconnectedTwo_no

-- 6. Empty vertex list.
example :
    gridGraphMaxDegreeThreeHamiltonianPathDec
      (bitEncode ([] : GridGraphHamiltonianCircuitInstance)) = false := by
  simp only [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  have := hw.2.1.1
  simp at this

-- 7. Duplicate site `(1, 0)` represented as both `(1 - 0, 0 - 0)` and `(2 - 1, 3 - 3)`.
private abbrev duplicateSite : GridGraphHamiltonianCircuitInstance :=
  [pt 1 0 0 0, pt 2 1 3 3]

example : gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode duplicateSite) = false := by
  simp only [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  have hnd := hw.1
  simp only [GridGraphHamiltonianCircuit.WellFormed, duplicateSite, List.map_cons, List.map_nil,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  apply hnd.1
  funext k
  fin_cases k <;> simp [site]

-- 8. Noncanonical binary encoding (`[false]` decodes to `2`) of the single-vertex instance
-- `[(2, 0)]`.
private abbrev noncanonSingle : List Bool :=
  delimit (delimit (delimit [false] ++ []) ++ (delimit [] ++ []))

example : gridGraphMaxDegreeThreeHamiltonianPathDec noncanonSingle = true := by
  classical
  have hdec : bitDecode (α := GridGraphHamiltonianCircuitInstance) noncanonSingle =
      some [pt 2 0 0 0] := by decide
  simp only [gridGraphMaxDegreeThreeHamiltonianPathDec, hdec, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [GridGraphHamiltonianCircuit.WellFormed]
  · unfold HamiltonianPathUndirected.WellFormed
    decide
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp)
  · refine ⟨[⟨0, by decide⟩], by simp, by simp, ?_, ?_⟩
    · intro v
      fin_cases v
      simp
    · intro j hj
      simp at hj

-- 9. Malformed bitstring `[true]`.
example : gridGraphMaxDegreeThreeHamiltonianPathDec [true] = false := by
  have h : bitDecode (α := GridGraphHamiltonianCircuitInstance) [true] = none := rfl
  simp [gridGraphMaxDegreeThreeHamiltonianPathDec, h]

-- 10. Verifier agreement on accepted and rejected inputs.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode lPath).length ∧
      R (bitEncode lPath, w) = true) ∧
    (¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode degFourStar).length ∧
      R (bitEncode degFourStar, w) = true) ∧
    (¬ ∃ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length ∧
      R ([true], w) = true) := by
  obtain ⟨p, R, hR, spec⟩ := gridGraphMaxDegreeThreeHamiltonianPath_mem_NP
  refine ⟨p, R, hR, (spec _).mp lPath_yes, ?_, ?_⟩
  · rw [← spec, degFourStar_no]
    decide
  · rw [← spec]
    have h : bitDecode (α := GridGraphHamiltonianCircuitInstance) [true] = none := rfl
    simp [gridGraphMaxDegreeThreeHamiltonianPathDec, h]

end CSLibExtTest.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPathMemNP
