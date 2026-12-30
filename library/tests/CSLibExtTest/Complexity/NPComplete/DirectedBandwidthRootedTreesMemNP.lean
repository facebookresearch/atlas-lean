/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DirectedBandwidthRootedTreesMemNP

/-!
# DIRECTED BANDWIDTH for rooted directed trees with out-degree at most 2: NP membership tests

The tests check `directedBandwidthRootedTreesDec` and the polynomial-time verifier given by
`directedBandwidthRootedTrees_mem_NP` on:

* `singleton` (`(1, [], 1)`): degenerate one-vertex tree with no arcs, accepted;
* `binaryTreeYes` (`(4, [(0, 1), (0, 2), (1, 3)], 2)`): four-vertex rooted binary tree with bound 2,
  accepted;
* `binaryTreeNo` (`(4, [(0, 1), (0, 2), (1, 3)], 1)`): the same tree with bound 1, rejected because
  the root has two children;
* `zeroVertices` (`(0, [], 0)`), `zeroBound` (`(1, [], 0)`), and `boundTooLarge` (`(1, [], 2)`):
  degenerate parameter cases, rejected;
* `outDegThree` (`(4, [(0, 1), (0, 2), (0, 3)], 3)`): tree with out-degree 3, rejected;
* `inDegTwo` (`(3, [(0, 2), (1, 2)], 2)`): tree with in-degree 2, rejected;
* `disconnected` (`(2, [], 1)`): disconnected two-vertex digraph, rejected;
* the empty bitstring `[]` and malformed bitstring `[true]`, both rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedBandwidthRootedTreesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth (DirectedBandwidthInstance)
open MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees

private abbrev singleton : DirectedBandwidthInstance := (1, [], 1)

private abbrev binaryTreeYes : DirectedBandwidthInstance :=
  (4, [(0, 1), (0, 2), (1, 3)], 2)

private abbrev binaryTreeNo : DirectedBandwidthInstance :=
  (4, [(0, 1), (0, 2), (1, 3)], 1)

private abbrev zeroVertices : DirectedBandwidthInstance := (0, [], 0)
private abbrev zeroBound : DirectedBandwidthInstance := (1, [], 0)
private abbrev boundTooLarge : DirectedBandwidthInstance := (1, [], 2)
private abbrev outDegThree : DirectedBandwidthInstance := (4, [(0, 1), (0, 2), (0, 3)], 3)
private abbrev inDegTwo : DirectedBandwidthInstance := (3, [(0, 2), (1, 2)], 2)
private abbrev disconnected : DirectedBandwidthInstance := (2, [], 1)

private theorem singleton_accepted :
    directedBandwidthRootedTreesDec (bitEncode singleton) = true := by
  simp only [directedBandwidthRootedTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by decide, by simp⟩, fun v hv => ?_, by decide, by decide⟩, ?_, ?_⟩,
    [0], List.Perm.refl _, by simp⟩
  · cases hv with
    | single h => simp at h
    | tail _ h => simp at h
  · rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin]
    refine ⟨SimpleGraph.Connected.mk fun u v => by rw [Subsingleton.elim u v], ?_⟩
    have hempty : (Graph singleton).toSimpleGraphInclusive.edgeSet = ∅ := by
      ext e
      induction e with
      | h u v =>
        simp [Digraph.toSimpleGraphInclusive, Graph]
    rw [hempty, Nat.card_coe_set_eq, Set.ncard_empty]
  · intro v
    simp

private theorem binaryTreeYes_accepted :
    directedBandwidthRootedTreesDec (bitEncode binaryTreeYes) = true := by
  simp only [directedBandwidthRootedTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
  have htrans : ∀ u v, Relation.TransGen (fun x y => (x, y) ∈ binaryTreeYes.2.1) u v → u < v := by
    intro u v h
    induction h with
    | single hab =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hbc ih =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hbc
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine ⟨⟨⟨⟨by decide, by decide⟩, fun v hv => lt_irrefl v (htrans v v hv), by decide, by decide⟩,
    ?_, ?_⟩, [0, 1, 2, 3], by decide, by decide⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin]
    have h01 : (Graph binaryTreeYes).toSimpleGraphInclusive.Adj 0 1 :=
      ⟨by decide, Or.inl (by simp [Graph])⟩
    have h02 : (Graph binaryTreeYes).toSimpleGraphInclusive.Adj 0 2 :=
      ⟨by decide, Or.inl (by simp [Graph])⟩
    have h13 : (Graph binaryTreeYes).toSimpleGraphInclusive.Adj 1 3 :=
      ⟨by decide, Or.inl (by simp [Graph])⟩
    have hreach : ∀ v : Fin 4, (Graph binaryTreeYes).toSimpleGraphInclusive.Reachable 0 v := by
      rintro ⟨v, hv⟩
      match v with
      | 0 => exact SimpleGraph.Reachable.refl 0
      | 1 => exact h01.reachable
      | 2 => exact h02.reachable
      | 3 => exact h01.reachable.trans h13.reachable
    refine ⟨SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v), ?_⟩
    have hset : (Graph binaryTreeYes).toSimpleGraphInclusive.edgeSet =
        (({s((0 : Fin 4), 1), s((0 : Fin 4), 2), s((1 : Fin 4), 3)} : Finset (Sym2 (Fin 4))) :
          Set (Sym2 (Fin 4))) := by
      ext e
      induction e with
      | h u v =>
        simp only [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive,
          SimpleGraph.fromRel_adj, Graph, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, Fin.ext_iff]
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        dsimp only
        match u, v with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
        | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  · intro v
    match v with
    | 0 | 1 | 2 | 3 => decide
    | v + 4 =>
      have h1 : ((Finset.range binaryTreeYes.1).filter fun u =>
          (u, v + 4) ∈ binaryTreeYes.2.1) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and,
          List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        omega
      have h2 : ((Finset.range binaryTreeYes.1).filter fun w =>
          (v + 4, w) ∈ binaryTreeYes.2.1) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and,
          List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        omega
      rw [h1, h2]
      simp

private theorem binaryTreeNo_rejected :
    directedBandwidthRootedTreesDec (bitEncode binaryTreeNo) = false := by
  have hf : ¬ MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth.DirectedBandwidthFeasible
      binaryTreeNo := by
    rintro ⟨perm, hperm, hbw⟩
    have h1 : perm.idxOf 0 < perm.idxOf 1 ∧ perm.idxOf 1 - perm.idxOf 0 ≤ 1 :=
      hbw (0, 1) (by simp)
    have h2 : perm.idxOf 0 < perm.idxOf 2 ∧ perm.idxOf 2 - perm.idxOf 0 ≤ 1 :=
      hbw (0, 2) (by simp)
    have hne : perm.idxOf 1 ≠ perm.idxOf 2 := by
      intro heq
      have hm1 : 1 ∈ perm := hperm.mem_iff.mpr (by decide)
      have hm2 : 2 ∈ perm := hperm.mem_iff.mpr (by decide)
      have hlt1 : perm.idxOf 1 < perm.length := List.idxOf_lt_length_of_mem hm1
      have hlt2 : perm.idxOf 2 < perm.length := List.idxOf_lt_length_of_mem hm2
      have h12 : (1 : ℕ) = 2 := by
        calc (1 : ℕ) = perm[perm.idxOf 1]'hlt1 := (List.getElem_idxOf hlt1).symm
          _ = perm[perm.idxOf 2]'hlt2 := by simp [heq]
          _ = 2 := List.getElem_idxOf hlt2
      omega
    omega
  simp [directedBandwidthRootedTreesDec, hf]

private theorem zeroVertices_rejected :
    directedBandwidthRootedTreesDec (bitEncode zeroVertices) = false := by
  have hw : ¬ WellFormed zeroVertices := fun h => by have := h.1.2.2.1; simp at this
  simp [directedBandwidthRootedTreesDec, hw]

private theorem zeroBound_rejected :
    directedBandwidthRootedTreesDec (bitEncode zeroBound) = false := by
  have hw : ¬ WellFormed zeroBound := fun h => by have := h.1.2.2.1; simp at this
  simp [directedBandwidthRootedTreesDec, hw]

private theorem boundTooLarge_rejected :
    directedBandwidthRootedTreesDec (bitEncode boundTooLarge) = false := by
  have hw : ¬ WellFormed boundTooLarge := fun h => by have := h.1.2.2.2; simp at this
  simp [directedBandwidthRootedTreesDec, hw]

private theorem outDegThree_rejected :
    directedBandwidthRootedTreesDec (bitEncode outDegThree) = false := by
  have hw : ¬ WellFormed outDegThree := by
    intro h
    have h0 := (h.2.2 0).2
    have hcard :
        ((Finset.range outDegThree.1).filter fun w => (0, w) ∈ outDegThree.2.1).card = 3 := by
      decide
    omega
  simp [directedBandwidthRootedTreesDec, hw]

private theorem inDegTwo_rejected :
    directedBandwidthRootedTreesDec (bitEncode inDegTwo) = false := by
  have hw : ¬ WellFormed inDegTwo := by
    intro h
    have h2 := (h.2.2 2).1
    have hcard :
        ((Finset.range inDegTwo.1).filter fun u => (u, 2) ∈ inDegTwo.2.1).card = 2 := by
      decide
    omega
  simp [directedBandwidthRootedTreesDec, hw]

private theorem disconnected_rejected :
    directedBandwidthRootedTreesDec (bitEncode disconnected) = false := by
  have hw : ¬ WellFormed disconnected := by
    intro h
    obtain ⟨w⟩ := h.2.1.connected (0 : Fin 2) 1
    cases w with
    | cons hadj _ => simp [Digraph.toSimpleGraphInclusive, Graph] at hadj
  simp [directedBandwidthRootedTreesDec, hw]

private theorem emptyBits_rejected :
    directedBandwidthRootedTreesDec [] = false := by
  have h : bitDecode (α := DirectedBandwidthInstance) [] = none := rfl
  simp [directedBandwidthRootedTreesDec, h]

private theorem malformedBits_rejected :
    directedBandwidthRootedTreesDec [true] = false := by
  have h : bitDecode (α := DirectedBandwidthInstance) [true] = none := rfl
  simp [directedBandwidthRootedTreesDec, h]

-- One polynomial-time verifier from NP membership answers every test case above correctly.
example : ∃ (P : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ e ∈ [(bitEncode singleton, true), (bitEncode binaryTreeYes, true),
        (bitEncode binaryTreeNo, false), (bitEncode zeroVertices, false),
        (bitEncode zeroBound, false), (bitEncode boundTooLarge, false),
        (bitEncode outDegThree, false), (bitEncode inDegTwo, false),
        (bitEncode disconnected, false), ([], false), ([true], false)],
        (∃ w : List Bool, w.length ≤ P.eval e.1.length ∧ R (e.1, w) = true) ↔ e.2 = true := by
  obtain ⟨P, R, hR, h⟩ := directedBandwidthRootedTrees_mem_NP
  refine ⟨P, R, hR, fun e he => ?_⟩
  rw [← h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [singleton_accepted]
  · simp [binaryTreeYes_accepted]
  · simp [binaryTreeNo_rejected]
  · simp [zeroVertices_rejected]
  · simp [zeroBound_rejected]
  · simp [boundTooLarge_rejected]
  · simp [outDegThree_rejected]
  · simp [inDegTwo_rejected]
  · simp [disconnected_rejected]
  · simp [emptyBits_rejected]
  · simp [malformedBits_rejected]

end CSLibExtTest.Complexity.NPComplete.DirectedBandwidthRootedTreesMemNP
