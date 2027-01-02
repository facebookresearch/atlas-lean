/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SteinerTreeSplitGraphsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for STEINER TREE IN SPLIT GRAPHS definitions and SAT reduction

This test file checks:
1. The exact type of `satDec_polyManyOneRed_steinerTreeSplitGraphs` and its `Cslib.CookLevin` alias.
2. NP-hardness transfer from `Cslib.Complexity.CookLevin.Hardness.satDec_npHard` and reflexivity
   composition.
3. The acceptance equivalence of `steinerTreeSplitGraphsDec` on canonically encoded instances.
4. A single-vertex degenerate yes-instance with budget `K = 0`.
5. A 3-vertex split-graph path accepted at budget `K = 2` and rejected at budget `K = 1`.
6. Rejection of the non-split 4-cycle `C₄`, the disconnected 2-vertex empty graph, the 0-vertex
   graph, and a non-unit-weight instance.
7. Rejection of empty and truncated (undecodable) bitstrings `[]` and `[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeSplitGraphs

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

-- 1. The statement with its exact type and its `Cslib.CookLevin` alias.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec steinerTreeSplitGraphsDec :=
  satDec_polyManyOneRed_steinerTreeSplitGraphs

example : Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec steinerTreeSplitGraphsDec :=
  satDec_polyManyOneRed_steinerTreeSplitGraphs

-- 2. NP-hardness transfer via SAT and composition with reflexivity.
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.Complexity.PolyManyOneRed L steinerTreeSplitGraphsDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_steinerTreeSplitGraphs L hL

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec steinerTreeSplitGraphsDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_steinerTreeSplitGraphs
    (Cslib.Complexity.PolyManyOneRed.refl _)

-- 3. Canonical encoding acceptance equivalence.
example (i : SteinerTreeInstance) :
    steinerTreeSplitGraphsDec (bitEncode i) = true ↔ WellFormed i ∧ SteinerTreeFeasible i := by
  classical
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode]

-- 4. Single-vertex degenerate yes-instance with budget `K = 0`.
private abbrev singleVertex : SteinerTreeInstance := (1, [], [0], 0)

private theorem singleVertex_wellFormed : WellFormed singleVertex := by
  refine ⟨⟨by decide, by simp, by simp, by decide, by decide⟩, by simp, ?_, ?_⟩
  · let : Nonempty (Fin 1) := ⟨0⟩
    refine ⟨fun u v => ?_⟩
    rw [Subsingleton.elim u v]
  · refine ⟨Set.univ, ?_, ?_⟩
    · intro a _ b _ hab
      exact absurd (Subsingleton.elim a b) hab
    · intro a ha
      simp at ha

private theorem singleVertex_feasible : SteinerTreeFeasible singleVertex := by
  refine ⟨[], List.nil_sublist _, by simp, by simp, ?_⟩
  intro a ha hal b hb hbl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  subst ha; subst hb
  rfl

example : steinerTreeSplitGraphsDec (bitEncode singleVertex) = true := by
  classical
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode, singleVertex_wellFormed,
    singleVertex_feasible]

-- 5. A 3-vertex path `0 - 1 - 2` (split graph with clique `{1}` and independent set `{0, 2}`):
-- accepted at `K = 2` and rejected at `K = 1`.
private abbrev pathYes : SteinerTreeInstance := (3, [(0, 1, 1), (1, 2, 1)], [0, 2], 2)
private abbrev pathNo : SteinerTreeInstance := (3, [(0, 1, 1), (1, 2, 1)], [0, 2], 1)

private theorem path_wellFormed (K : ℕ) :
    WellFormed (3, [(0, 1, 1), (1, 2, 1)], [0, 2], K) := by
  set i : SteinerTreeInstance := (3, [(0, 1, 1), (1, 2, 1)], [0, 2], K)
  have hSWF : MetaMathlibExt.Complexity.NPComplete.SteinerTree.WellFormed i := by
    refine ⟨by change ([(0, 1, 1), (1, 2, 1)] : List (ℕ × ℕ × ℕ)).Nodup; decide, ?_, ?_,
      by change ([0, 2] : List ℕ).Nodup; decide,
      by change ∀ t ∈ ([0, 2] : List ℕ), t < 3; decide⟩
    · intro e he
      simp only [i, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> (change _ < 3 ∧ _ < 3 ∧ _ ≠ _ ∧ 0 < _; decide)
    · intro e1 he1 e2 he2 h
      simp only [i, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp at h ⊢
  have hw1 : ∀ e ∈ i.2.1, e.2.2 = 1 := by
    intro e he
    simp only [i, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  have hadj01 : (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph i i.2.1).Adj 0 1 :=
    ⟨by change (0 : Fin 3) ≠ 1; decide, Or.inl (by simp [i])⟩
  have hadj12 : (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph i i.2.1).Adj 1 2 :=
    ⟨by change (1 : Fin 3) ≠ 2; decide, Or.inl (by simp [i])⟩
  have hconn : (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph i i.2.1).Connected := by
    let : Nonempty (Fin 3) := ⟨0⟩
    refine ⟨fun u v => ?_⟩
    have hr : ∀ x : Fin 3,
        (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph i i.2.1).Reachable 1 x := by
      intro x
      fin_cases x
      · exact hadj01.symm.reachable
      · rfl
      · exact hadj12.reachable
    exact (hr u).symm.trans (hr v)
  have hsplit : IsSplitGraph (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph i i.2.1) := by
    refine ⟨{1}, ?_, ?_⟩
    · intro a ha b hb hab
      exact absurd (ha.trans hb.symm) hab
    · intro a ha b hb hab hadj
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha hb
      fin_cases a <;> fin_cases b <;> simp_all [i,
        MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph,
        Cslib.Complexity.Karp.edgeGraph]
  exact ⟨hSWF, hw1, hconn, hsplit⟩

example : steinerTreeSplitGraphsDec (bitEncode pathYes) = true := by
  classical
  have hfeas : SteinerTreeFeasible pathYes := by
    refine ⟨[(0, 1, 1), (1, 2, 1)], List.Sublist.refl _, by decide, by decide, ?_⟩
    intro a ha hal b hb hbl
    have h01 : (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph pathYes
        [(0, 1, 1), (1, 2, 1)]).Adj 0 1 := ⟨by decide, Or.inl (by simp)⟩
    have h12 : (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph pathYes
        [(0, 1, 1), (1, 2, 1)]).Adj 1 2 := ⟨by decide, Or.inl (by simp)⟩
    have h02 := h01.reachable.trans h12.reachable
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact h02
    · exact h02.symm
    · rfl
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode, path_wellFormed 2, hfeas]

example : steinerTreeSplitGraphsDec (bitEncode pathNo) = false := by
  classical
  have hnofeas : ¬ SteinerTreeFeasible pathNo := by
    rintro ⟨T, hsub, hwt, -, hreach⟩
    have h02 := hreach 0 (by simp) (by decide) 2 (by simp) (by decide)
    have hlen : T.length ≤ 1 := by
      have h1 : ∀ e ∈ T, e.2.2 = 1 := by
        intro e he
        have hm := hsub.subset he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> rfl
      have hsum : (T.map fun e => e.2.2).sum = T.length := by
        rw [List.map_congr_left (g := fun _ => 1) h1, List.map_const', List.sum_replicate,
          smul_eq_mul, mul_one]
      rw [← hsum]
      exact hwt
    have hcases : T = [] ∨ T = [(0, 1, 1)] ∨ T = [(1, 2, 1)] := by
      cases T with
      | nil => exact Or.inl rfl
      | cons e rest =>
        obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        have hm := hsub.subset (by simp : e ∈ [e])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rcases hcases with rfl | rfl | rfl
    · obtain ⟨p⟩ := h02
      cases p with
      | cons hadj _ =>
        simp [MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph,
          Cslib.Complexity.Karp.edgeGraph] at hadj
    · have h2iso : ∀ u, ¬ (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph
          pathNo [(0, 1, 1)]).Adj 2 u := by
        intro u
        fin_cases u <;> simp [MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph,
          Cslib.Complexity.Karp.edgeGraph]
      obtain ⟨q⟩ := h02.symm
      cases q with
      | cons hadj _ => exact h2iso _ hadj
    · have h0iso : ∀ u, ¬ (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph
          pathNo [(1, 2, 1)]).Adj 0 u := by
        intro u
        fin_cases u <;> simp [MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph,
          Cslib.Complexity.Karp.edgeGraph]
      obtain ⟨p⟩ := h02
      cases p with
      | cons hadj _ => exact h0iso _ hadj
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode, hnofeas]

-- 6. Rejection of C₄ (non-split), 2-vertex empty graph (disconnected), 0-vertex graph,
-- and non-unit-weight instance.
private abbrev cycle4 : SteinerTreeInstance :=
  (4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1)], [0, 2], 2)

example : steinerTreeSplitGraphsDec (bitEncode cycle4) = false := by
  classical
  have hnotSplit : ¬ IsSplitGraph
      (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph cycle4 cycle4.2.1) := by
    rintro ⟨S, hcl, hind⟩
    have h02 : ¬ (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph cycle4
        cycle4.2.1).Adj 0 2 := by
      simp [cycle4, MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph,
        Cslib.Complexity.Karp.edgeGraph]
    have h13 : ¬ (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph cycle4
        cycle4.2.1).Adj 1 3 := by
      simp [cycle4, MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph,
        Cslib.Complexity.Karp.edgeGraph]
    have h01 : (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph cycle4
        cycle4.2.1).Adj 0 1 := ⟨by decide, Or.inl (by simp [cycle4])⟩
    have h12 : (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph cycle4
        cycle4.2.1).Adj 1 2 := ⟨by decide, Or.inl (by simp [cycle4])⟩
    have h23 : (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph cycle4
        cycle4.2.1).Adj 2 3 := ⟨by decide, Or.inl (by simp [cycle4])⟩
    have h30 : (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph cycle4
        cycle4.2.1).Adj 3 0 := ⟨by decide, Or.inl (by simp [cycle4])⟩
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
    · exact h02 (hcl h0 h2 (by decide))
    · exact h02 (hcl h0 h2 (by decide))
    · exact h13 (hcl h1 h3 (by decide))
    · exact hind h2 h3 (by decide) h23
    · exact h02 (hcl h0 h2 (by decide))
    · exact h02 (hcl h0 h2 (by decide))
    · exact hind h1 h2 (by decide) h12
    · exact hind h1 h2 (by decide) h12
    · exact h13 (hcl h1 h3 (by decide))
    · exact hind h3 h0 (by decide) h30
    · exact h13 (hcl h1 h3 (by decide))
    · exact hind h3 h0 (by decide) h30
    · exact hind h0 h1 (by decide) h01
    · exact hind h0 h1 (by decide) h01
    · exact hind h0 h1 (by decide) h01
    · exact hind h0 h1 (by decide) h01
  have hnotWF : ¬ WellFormed cycle4 := fun h => hnotSplit h.2.2.2
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode, hnotWF]

example : steinerTreeSplitGraphsDec (bitEncode ((2, [], [0], 0) : SteinerTreeInstance)) = false := by
  classical
  have hnotConn : ¬ (MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph
      (2, [], [0], 0) []).Connected := by
    intro h
    obtain ⟨p⟩ := h.preconnected 0 1
    cases p with
    | cons hadj _ =>
      simp [MetaMathlibExt.Complexity.NPComplete.SteinerTree.Graph,
        Cslib.Complexity.Karp.edgeGraph] at hadj
  have hnotWF : ¬ WellFormed (2, [], [0], 0) := fun h => hnotConn h.2.2.1
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode, hnotWF]

example : steinerTreeSplitGraphsDec (bitEncode ((0, [], [], 0) : SteinerTreeInstance)) = false := by
  classical
  have hnotWF : ¬ WellFormed (0, [], [], 0) := fun h =>
    Fin.elim0 h.2.2.1.nonempty.some
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode, hnotWF]

example : steinerTreeSplitGraphsDec
    (bitEncode ((2, [(0, 1, 2)], [0, 1], 2) : SteinerTreeInstance)) = false := by
  classical
  have hnotWF : ¬ WellFormed (2, [(0, 1, 2)], [0, 1], 2) := fun h => by
    have := h.2.1 (0, 1, 2) (by simp)
    norm_num at this
  simp [steinerTreeSplitGraphsDec, bitDecode_bitEncode, hnotWF]

-- 7. Empty and truncated bitstrings are rejected.
example : steinerTreeSplitGraphsDec [] = false := rfl

example : steinerTreeSplitGraphsDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeSplitGraphsDec, h]

end CSLibExtTest.Complexity.NPComplete.SteinerTreeSplitGraphs
