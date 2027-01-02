/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.BinaryTreePartialGridRecognitionMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# BINARY TREE ∩ PARTIAL GRID RECOGNITION: NP membership tests

Tests covering degenerate instances (empty graph, single vertex), positive instances (three-leaf
star, noncanonical binary encoding of a one-edge tree), negative instances (four-leaf star,
disconnected four-cycle plus isolated vertex with `n - 1` edges, degree at most `3` and a grid
embedding, triangle, duplicate edge, reversed edge, self-loop, out-of-range vertex, empty and
truncated bit strings), and extraction of the polynomial-time verifier equivalence from
`binaryTreePartialGridRecognition_mem_NP`. We also test the decoded check on concrete records,
including a repeated vertex id, and check three pairs of bit strings that fail to decode.
-/

namespace CSLibExtTest.Complexity.NPComplete.BinaryTreePartialGridRecognitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding
  (UnitLengthTreeGridEmbeddingInstance Graph UnitLengthTreeGridEmbeddingFeasible)
open MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition
open StatMech.Lattice (Site hypercubicLattice)

private abbrev emptyGraph : UnitLengthTreeGridEmbeddingInstance := (0, [])
private abbrev singleVertex : UnitLengthTreeGridEmbeddingInstance := (1, [])
private abbrev edgeInst : UnitLengthTreeGridEmbeddingInstance := (2, [(0, 1)])
private abbrev claw3 : UnitLengthTreeGridEmbeddingInstance := (4, [(0, 1), (0, 2), (0, 3)])
private abbrev star4 : UnitLengthTreeGridEmbeddingInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4)])
private abbrev c4PlusIso : UnitLengthTreeGridEmbeddingInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 0)])
private abbrev triangle : UnitLengthTreeGridEmbeddingInstance := (3, [(0, 1), (1, 2), (2, 0)])

example : check singleVertex [(0, 0, 0, 0, 0, [])] = true := by decide

example : check edgeInst [(0, 0, 0, 0, 0, [1]), (1, 1, 0, 0, 1, [0])] = true := by decide

-- The second record repeats the first vertex's id instead of giving its own index.
example : check edgeInst [(0, 0, 0, 0, 0, [1]), (0, 1, 0, 0, 1, [0])] = false := by decide

-- The isolated vertex lists a parent but has no incident edge.
example : check c4PlusIso
    [(0, 0, 0, 0, 0, [1, 3]), (1, 1, 0, 0, 1, [0, 2]), (2, 1, 1, 1, 2, [1, 3]),
      (3, 0, 1, 2, 3, [2, 0]), (4, 2, 0, 0, 1, [])] = false := by decide

-- A malformed witness, a truncated witness and a malformed instance, respectively.
example : bitDecode (α := UnitLengthTreeGridEmbeddingInstance × List Rec)
    (delimit (bitEncode singleVertex) ++ [true]) = none := rfl

example : bitDecode (α := UnitLengthTreeGridEmbeddingInstance × List Rec)
    (delimit (bitEncode edgeInst) ++ (delimit (bitEncode ((0, 0, 0, 0, 0, [1]) : Rec)) ++ [true])) =
    none := rfl

example : bitDecode (α := UnitLengthTreeGridEmbeddingInstance × List Rec)
    (delimit [true] ++ bitEncode ([(0, 0, 0, 0, 0, [])] : List Rec)) = none := rfl

private theorem emptyGraph_rejected :
    binaryTreePartialGridRecognitionDec (bitEncode emptyGraph) = false := by
  classical
  simp only [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨⟨-, htree⟩, -⟩, -⟩
  exact Fin.elim0 htree.connected.nonempty.some

private theorem singleVertex_accepted :
    binaryTreePartialGridRecognitionDec (bitEncode singleVertex) = true := by
  classical
  simp only [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by decide, by simp⟩, SimpleGraph.IsTree.of_subsingleton⟩, fun v => ?_⟩, ?_⟩
  · refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  · refine ⟨⟨⟨fun _ => ![0, 0], fun {a b} h => ?_⟩, fun a b _ => Subsingleton.elim a b⟩⟩
    exact absurd h.1 (by simp [Subsingleton.elim a b])

private def claw3Site : Fin 4 → Site 2 := ![![0, 0], ![1, 0], ![-1, 0], ![0, 1]]

private theorem claw3_accepted :
    binaryTreePartialGridRecognitionDec (bitEncode claw3) = true := by
  classical
  simp only [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hconn : (Graph claw3).Connected := by
    refine ⟨fun u v => ?_⟩
    have h0 : ∀ w : Fin 4, (Graph claw3).Reachable 0 w := by
      intro w
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph, claw3])
      · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph, claw3])
      · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph, claw3])
    exact (h0 u).symm.trans (h0 v)
  have hcard : Nat.card (Graph claw3).edgeSet + 1 = Nat.card (Fin 4) := by
    have he : (Graph claw3).edgeFinset = {s(0, 1), s(0, 2), s(0, 3)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff]
        fin_cases u <;> fin_cases v <;>
          simp [Graph, Cslib.Complexity.Karp.edgeGraph, claw3]
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, he,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have htree : (Graph claw3).IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  have hinj : Function.Injective claw3Site := by decide
  refine ⟨⟨⟨⟨by decide, by decide⟩, htree⟩, fun v => ?_⟩, ?_⟩
  · have hsub : (Graph claw3).neighborSet v ⊆
        ((Finset.univ.erase v : Finset (Fin 4)) : Set (Fin 4)) := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨((SimpleGraph.mem_neighborSet _ _ _).mp hw).ne.symm, Finset.mem_univ w⟩
    refine (Set.ncard_le_ncard hsub).trans ?_
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]
    decide
  · refine ⟨⟨⟨claw3Site, fun {a b} h => ?_⟩, hinj⟩⟩
    rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, claw3, claw3Site]

private theorem star4_rejected :
    binaryTreePartialGridRecognitionDec (bitEncode star4) = false := by
  classical
  simp only [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hdeg⟩, -⟩
  have hsub : (({1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) ⊆ (Graph star4).neighborSet 0 := by
    intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, star4]
  have h4 := (Set.ncard_le_ncard hsub).trans (hdeg 0)
  rw [Set.ncard_coe_finset] at h4
  exact absurd h4 (by decide)

private def c4PlusIsoSite : Fin 5 → Site 2 :=
  ![![0, 0], ![1, 0], ![1, 1], ![0, 1], ![2, 0]]

private theorem c4PlusIso_edges : c4PlusIso.2.length + 1 = c4PlusIso.1 := rfl

private theorem c4PlusIso_deg (v : Fin 5) :
    ((Graph c4PlusIso).neighborSet v).ncard ≤ 3 := by
  by_cases hv : v = 4
  · subst hv
    have hempty : (Graph c4PlusIso).neighborSet 4 = ∅ := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4PlusIso]
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le 3
  · have hsub : (Graph c4PlusIso).neighborSet v ⊆
        ((Finset.univ.filter fun w : Fin 5 => w ≠ 4 ∧ w ≠ v) : Set (Fin 5)) := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_filter]
      have hadj : (Graph c4PlusIso).Adj v w := (SimpleGraph.mem_neighborSet _ _ _).mp hw
      refine ⟨Finset.mem_univ w, ?_, hadj.ne.symm⟩
      intro hw4
      subst hw4
      fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4PlusIso] at hadj
    refine (Set.ncard_le_ncard hsub).trans ?_
    rw [Set.ncard_coe_finset]
    fin_cases v <;> first | exact absurd rfl hv | decide

private theorem c4PlusIso_feasible : UnitLengthTreeGridEmbeddingFeasible c4PlusIso := by
  have hinj : Function.Injective c4PlusIsoSite := by decide
  refine ⟨⟨⟨c4PlusIsoSite, fun {a b} h => ?_⟩, hinj⟩⟩
  rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, c4PlusIso, c4PlusIsoSite]

/-- Four-cycle plus an isolated vertex has `n - 1` edges, satisfies the degree bound, and embeds in
the grid, yet is rejected because it is disconnected. -/
private theorem c4PlusIso_rejected :
    binaryTreePartialGridRecognitionDec (bitEncode c4PlusIso) = false := by
  classical
  simp only [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨⟨-, htree⟩, -⟩, -⟩
  obtain ⟨p⟩ := htree.connected.preconnected 4 0
  cases p with
  | cons hadj _ =>
    rename_i w _
    fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4PlusIso] at hadj

example : c4PlusIso.2.length + 1 = c4PlusIso.1 ∧
    (∀ v : Fin 5, ((Graph c4PlusIso).neighborSet v).ncard ≤ 3) ∧
    UnitLengthTreeGridEmbeddingFeasible c4PlusIso ∧
    binaryTreePartialGridRecognitionDec (bitEncode c4PlusIso) = false :=
  ⟨c4PlusIso_edges, c4PlusIso_deg, c4PlusIso_feasible, c4PlusIso_rejected⟩

private theorem triangle_rejected :
    binaryTreePartialGridRecognitionDec (bitEncode triangle) = false := by
  classical
  simp only [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨⟨-, htree⟩, -⟩, -⟩
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triangle]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triangle]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, triangle]
  have hc : (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h20 .nil))).IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp [SimpleGraph.Walk.edges]
    · simp
    · simp [SimpleGraph.Walk.support]
  exact htree.isAcyclic _ hc

example : binaryTreePartialGridRecognitionDec
    (bitEncode ((2, [(0, 1), (0, 1)]) : UnitLengthTreeGridEmbeddingInstance)) = false := by
  classical
  simp [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.WellFormed]

example : binaryTreePartialGridRecognitionDec
    (bitEncode ((2, [(0, 1), (1, 0)]) : UnitLengthTreeGridEmbeddingInstance)) = false := by
  classical
  simp [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.WellFormed]

example : binaryTreePartialGridRecognitionDec
    (bitEncode ((1, [(0, 0)]) : UnitLengthTreeGridEmbeddingInstance)) = false := by
  classical
  simp [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.WellFormed]

example : binaryTreePartialGridRecognitionDec
    (bitEncode ((2, [(0, 2)]) : UnitLengthTreeGridEmbeddingInstance)) = false := by
  classical
  simp [binaryTreePartialGridRecognitionDec, bitDecode_bitEncode, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.WellFormed]

example : binaryTreePartialGridRecognitionDec [] = false := by
  have hd : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) [] = none := rfl
  simp [binaryTreePartialGridRecognitionDec, hd]

example : binaryTreePartialGridRecognitionDec [true] = false := by
  have hd : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) [true] = none := rfl
  simp [binaryTreePartialGridRecognitionDec, hd]

-- Noncanonical binary encoding of `(2, [(0, 1)])`: `[false]` decodes to `2`.
private def noncanonEdge : List Bool :=
  delimit [false] ++ delimit (delimit [] ++ [true])

private theorem noncanonEdge_decode :
    bitDecode (α := UnitLengthTreeGridEmbeddingInstance) noncanonEdge = some edgeInst := by
  rfl

private def edgeSite : Fin 2 → Site 2 := ![![0, 0], ![0, 1]]

private theorem noncanonEdge_accepted :
    binaryTreePartialGridRecognitionDec noncanonEdge = true := by
  classical
  rw [binaryTreePartialGridRecognitionDec, noncanonEdge_decode, decide_eq_true_eq]
  have hgraph : Graph edgeInst = ⊤ := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.top_adj, edgeInst]
    fin_cases u <;> fin_cases v <;> decide
  have hinj : Function.Injective edgeSite := by decide
  refine ⟨⟨⟨⟨by decide, by decide⟩, ?_⟩, fun v => ?_⟩, ?_⟩
  · rw [hgraph]
    exact ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  · refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  · refine ⟨⟨⟨edgeSite, fun {a b} h => ?_⟩, hinj⟩⟩
    rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, edgeInst, edgeSite]

/-- Extract the polynomial-time verifier from `binaryTreePartialGridRecognition_mem_NP` and check
it on positive, negative, degenerate, noncanonical, and undecodable inputs. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode singleVertex).length ∧
      R (bitEncode singleVertex, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode claw3).length ∧
      R (bitEncode claw3, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval noncanonEdge.length ∧
      R (noncanonEdge, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode emptyGraph).length →
      R (bitEncode emptyGraph, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode star4).length →
      R (bitEncode star4, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode c4PlusIso).length →
      R (bitEncode c4PlusIso, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length →
      R (bitEncode triangle, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval [true].length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, hiff⟩ := binaryTreePartialGridRecognition_mem_NP
  refine ⟨p, R, hR, (hiff _).mp singleVertex_accepted, (hiff _).mp claw3_accepted,
    (hiff _).mp noncanonEdge_accepted, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    cases hr : R (bitEncode emptyGraph, w) with
    | false => rfl
    | true =>
      have ha := (hiff _).mpr ⟨w, hw, hr⟩
      rw [emptyGraph_rejected] at ha
      contradiction
  · intro w hw
    cases hr : R (bitEncode star4, w) with
    | false => rfl
    | true =>
      have ha := (hiff _).mpr ⟨w, hw, hr⟩
      rw [star4_rejected] at ha
      contradiction
  · intro w hw
    cases hr : R (bitEncode c4PlusIso, w) with
    | false => rfl
    | true =>
      have ha := (hiff _).mpr ⟨w, hw, hr⟩
      rw [c4PlusIso_rejected] at ha
      contradiction
  · intro w hw
    cases hr : R (bitEncode triangle, w) with
    | false => rfl
    | true =>
      have ha := (hiff _).mpr ⟨w, hw, hr⟩
      rw [triangle_rejected] at ha
      contradiction
  · intro w hw
    cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (hiff _).mpr ⟨w, hw, hr⟩
      have hbad : binaryTreePartialGridRecognitionDec [true] = false := by
        have hd : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) [true] = none := rfl
        simp [binaryTreePartialGridRecognitionDec, hd]
      rw [hbad] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.BinaryTreePartialGridRecognitionMemNP
