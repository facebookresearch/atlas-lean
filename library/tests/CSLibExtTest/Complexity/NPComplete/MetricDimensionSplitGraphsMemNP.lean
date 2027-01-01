/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MetricDimensionSplitGraphsMemNP

/-!
# Tests for METRIC DIMENSION for split graphs in NP

Exercises the NP verifier guarantee of `metricDimensionSplitGraphs_mem_NP` on:

* yes-instances: the single-vertex graph `(1, [], 1)`, the four-vertex path `P_4` of diameter 3
  with `K = 1`, the star `K_{1,3}` with `K = 2`, and a noncanonical encoding of `(2, [(0, 1)], 1)`;
* no-instances: the empty graph `(0, [], 0)`, zero bound `(1, [], 0)`, bound exceeding vertex count
  `(2, [(0, 1)], 3)`, reversed duplicate edge `(2, [(0, 1), (1, 0)], 1)`, self-loop
  `(2, [(0, 0), (0, 1)], 1)`, disconnected split graph `(2, [], 1)`, connected non-split cycle
  `C_4` with `K = 2`, infeasible triangle `K_3` with `K = 1`, and malformed bit strings `[]` and
  `[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MetricDimensionSplitGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open Computability
open MetaMathlibExt.Complexity.NPComplete
open MetricDimension (MetricDimensionInstance Graph MetricDimensionFeasible)
open MetricDimensionSplitGraphs (metricDimensionSplitGraphsDec metricDimensionSplitGraphs_mem_NP)

private abbrev singleVertex : MetricDimensionInstance := (1, [], 1)
private abbrev pathFour : MetricDimensionInstance := (4, [(0, 1), (1, 2), (2, 3)], 1)
private abbrev starThree : MetricDimensionInstance := (4, [(0, 1), (0, 2), (0, 3)], 2)
private abbrev noncanonicalEdge : List Bool :=
  delimit [false] ++ (delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++ encodeNat 1)

private abbrev emptyGraph : MetricDimensionInstance := (0, [], 0)
private abbrev zeroBound : MetricDimensionInstance := (1, [], 0)
private abbrev boundTooLarge : MetricDimensionInstance := (2, [(0, 1)], 3)
private abbrev reversedEdge : MetricDimensionInstance := (2, [(0, 1), (1, 0)], 1)
private abbrev selfLoop : MetricDimensionInstance := (2, [(0, 0), (0, 1)], 1)
private abbrev disconnectedSplit : MetricDimensionInstance := (2, [], 1)
private abbrev cycleFour : MetricDimensionInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)
private abbrev triangleOne : MetricDimensionInstance := (3, [(0, 1), (1, 2), (0, 2)], 1)

private theorem singleVertex_yes :
    metricDimensionSplitGraphsDec (bitEncode singleVertex) = true := by
  classical
  simp only [metricDimensionSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by simp, ?_, by decide, by decide⟩, ?_⟩, ∅, by decide, ?_⟩
  · refine ⟨fun u v => ?_⟩
    rw [Subsingleton.elim u v]
  · refine ⟨Finset.univ, ?_, ?_⟩
    · intro x _ y _ hxy
      exact (hxy (Subsingleton.elim x y)).elim
    · intro x hx
      exact ((Finset.mem_compl.mp (Finset.mem_coe.mp hx)) (Finset.mem_univ x)).elim
  · intro u v huv
    exact (huv (Subsingleton.elim u v)).elim

private theorem pathFour_adj (u v : Fin 4) :
    (Graph pathFour).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem pathFour_yes :
    metricDimensionSplitGraphsDec (bitEncode pathFour) = true := by
  classical
  simp only [metricDimensionSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  have h01 : (Graph pathFour).Adj 0 1 := (pathFour_adj 0 1).mpr (by decide)
  have h12 : (Graph pathFour).Adj 1 2 := (pathFour_adj 1 2).mpr (by decide)
  have h23 : (Graph pathFour).Adj 2 3 := (pathFour_adj 2 3).mpr (by decide)
  have hconn : (Graph pathFour).Connected := by
    refine ⟨fun u v => ?_⟩
    have hr : ∀ x : Fin 4, (Graph pathFour).Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (hr u).symm.trans (hr v)
  have hd0 : (Graph pathFour).dist 0 0 = 0 := SimpleGraph.dist_self
  have hd1 : (Graph pathFour).dist 1 0 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr h01.symm
  have hd2 : (Graph pathFour).dist 2 0 = 2 := by
    have hc := (hconn 2 0).coe_dist_eq_edist
    have he : (Graph pathFour).edist 2 0 = 2 := by
      rw [SimpleGraph.edist_eq_two_iff]
      refine ⟨by decide, fun h => by simp [pathFour_adj] at h, 1, ?_⟩
      rw [SimpleGraph.mem_commonNeighbors]
      exact ⟨h12.symm, h01⟩
    exact_mod_cast hc.trans he
  have hd3 : (Graph pathFour).dist 3 0 = 3 := by
    have hle : (Graph pathFour).dist 3 0 ≤ 3 :=
      (SimpleGraph.dist_le (SimpleGraph.Walk.cons h23.symm
        (SimpleGraph.Walk.cons h12.symm (SimpleGraph.Walk.cons h01.symm .nil))))
    have hgt : 2 < (Graph pathFour).edist 3 0 := by
      rw [SimpleGraph.two_lt_edist_iff]
      refine ⟨by decide, fun h => by simp [pathFour_adj] at h, ?_⟩
      ext z
      simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
      fin_cases z <;> simp [pathFour_adj]
    have hgt' : 2 < (Graph pathFour).dist 3 0 := by
      have hc := (hconn 3 0).coe_dist_eq_edist
      exact_mod_cast hc ▸ hgt
    omega
  refine ⟨⟨⟨by decide, hconn, by decide, by decide⟩, ?_⟩, {0}, by decide, ?_⟩
  · refine ⟨{1, 2}, ?_, ?_⟩
    · intro x hx y hy hxy
      fin_cases x <;> fin_cases y <;> simp_all [pathFour_adj]
    · intro x hx y hy hxy hadj
      fin_cases x <;> fin_cases y <;> simp_all [pathFour_adj]
  · intro u v huv
    refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
    rw [SimpleGraph.dist_comm (u := 0) (v := v)]
    have hval : ∀ x : Fin 4, (Graph pathFour).dist x 0 = x.val := by
      intro x
      match x with
      | ⟨0, _⟩ => exact hd0
      | ⟨1, _⟩ => exact hd1
      | ⟨2, _⟩ => exact hd2
      | ⟨3, _⟩ => exact hd3
    rw [hval u, hval v]
    exact fun h => huv (Fin.ext h)

private theorem starThree_adj (u v : Fin 4) :
    (Graph starThree).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem starThree_yes :
    metricDimensionSplitGraphsDec (bitEncode starThree) = true := by
  classical
  simp only [metricDimensionSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  have h01 : (Graph starThree).Adj 0 1 := (starThree_adj 0 1).mpr (by decide)
  have h02 : (Graph starThree).Adj 0 2 := (starThree_adj 0 2).mpr (by decide)
  have h03 : (Graph starThree).Adj 0 3 := (starThree_adj 0 3).mpr (by decide)
  have hconn : (Graph starThree).Connected := by
    refine ⟨fun u v => ?_⟩
    have hr : ∀ x : Fin 4, (Graph starThree).Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h02.reachable
      · exact h03.reachable
    exact (hr u).symm.trans (hr v)
  have hd_two : ∀ x y : Fin 4, x ≠ y → (Graph starThree).Adj 0 x → (Graph starThree).Adj 0 y →
      ¬ (Graph starThree).Adj x y → (Graph starThree).dist x y = 2 := by
    intro x y hxy hx hy hna
    have hc := (hconn x y).coe_dist_eq_edist
    have he : (Graph starThree).edist x y = 2 := by
      rw [SimpleGraph.edist_eq_two_iff]
      refine ⟨hxy, hna, 0, ?_⟩
      rw [SimpleGraph.mem_commonNeighbors]
      exact ⟨hx.symm, hy.symm⟩
    exact_mod_cast hc.trans he
  have d01 : (Graph starThree).dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h01
  have d11 : (Graph starThree).dist 1 1 = 0 := SimpleGraph.dist_self
  have d21 : (Graph starThree).dist 2 1 = 2 :=
    hd_two 2 1 (by decide) h02 h01 (by simp [starThree_adj])
  have d31 : (Graph starThree).dist 3 1 = 2 :=
    hd_two 3 1 (by decide) h03 h01 (by simp [starThree_adj])
  have d02 : (Graph starThree).dist 0 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h02
  have d12 : (Graph starThree).dist 1 2 = 2 :=
    hd_two 1 2 (by decide) h01 h02 (by simp [starThree_adj])
  have d22 : (Graph starThree).dist 2 2 = 0 := SimpleGraph.dist_self
  have d32 : (Graph starThree).dist 3 2 = 2 :=
    hd_two 3 2 (by decide) h03 h02 (by simp [starThree_adj])
  refine ⟨⟨⟨by decide, hconn, by decide, by decide⟩, ?_⟩, {1, 2}, by decide, ?_⟩
  · refine ⟨{0}, ?_, ?_⟩
    · intro x hx y hy hxy
      have hx0 : x = 0 := Finset.mem_singleton.mp hx
      have hy0 : y = 0 := Finset.mem_singleton.mp hy
      exact (hxy (hx0.trans hy0.symm)).elim
    · intro x hx y hy _ hadj
      have hx0 : x ≠ 0 := by simpa using hx
      have hy0 : y ≠ 0 := by simpa using hy
      have h := (starThree_adj x y).mp hadj
      rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
        first | exact hx0 rfl | exact hy0 rfl
  · intro u v huv
    have h1 : ∀ x : Fin 4, (Graph starThree).dist x 1 =
        match x.val with | 0 => 1 | 1 => 0 | _ => 2 := by
      intro x
      match x with
      | ⟨0, _⟩ => exact d01
      | ⟨1, _⟩ => exact d11
      | ⟨2, _⟩ => exact d21
      | ⟨3, _⟩ => exact d31
    have h2 : ∀ x : Fin 4, (Graph starThree).dist x 2 =
        match x.val with | 0 => 1 | 2 => 0 | _ => 2 := by
      intro x
      match x with
      | ⟨0, _⟩ => exact d02
      | ⟨1, _⟩ => exact d12
      | ⟨2, _⟩ => exact d22
      | ⟨3, _⟩ => exact d32
    by_cases h : (Graph starThree).dist u 1 ≠ (Graph starThree).dist 1 v
    · exact ⟨1, by decide, h⟩
    · refine ⟨2, by decide, ?_⟩
      rw [SimpleGraph.dist_comm (u := 1) (v := v), h1 u, h1 v] at h
      rw [SimpleGraph.dist_comm (u := 2) (v := v), h2 u, h2 v]
      match u, v, huv, h with
      | ⟨0, _⟩, ⟨0, _⟩, huv, _ => exact (huv rfl).elim
      | ⟨1, _⟩, ⟨1, _⟩, huv, _ => exact (huv rfl).elim
      | ⟨2, _⟩, ⟨2, _⟩, huv, _ => exact (huv rfl).elim
      | ⟨3, _⟩, ⟨3, _⟩, huv, _ => exact (huv rfl).elim
      | ⟨2, _⟩, ⟨3, _⟩, _, _ => dsimp only; decide
      | ⟨3, _⟩, ⟨2, _⟩, _, _ => dsimp only; decide
      | ⟨0, _⟩, ⟨1, _⟩, _, h => exact (h (by dsimp only; decide)).elim
      | ⟨0, _⟩, ⟨2, _⟩, _, h => exact (h (by dsimp only; decide)).elim
      | ⟨0, _⟩, ⟨3, _⟩, _, h => exact (h (by dsimp only; decide)).elim
      | ⟨1, _⟩, ⟨0, _⟩, _, h => exact (h (by dsimp only; decide)).elim
      | ⟨1, _⟩, ⟨2, _⟩, _, h => exact (h (by dsimp only; decide)).elim
      | ⟨1, _⟩, ⟨3, _⟩, _, h => exact (h (by dsimp only; decide)).elim
      | ⟨2, _⟩, ⟨0, _⟩, _, h => exact (h (by dsimp only; decide)).elim
      | ⟨2, _⟩, ⟨1, _⟩, _, h => exact (h (by dsimp only; decide)).elim
      | ⟨3, _⟩, ⟨0, _⟩, _, h => exact (h (by dsimp only; decide)).elim
      | ⟨3, _⟩, ⟨1, _⟩, _, h => exact (h (by dsimp only; decide)).elim

private theorem noncanonicalEdge_yes :
    metricDimensionSplitGraphsDec noncanonicalEdge = true := by
  classical
  have hdec : bitDecode (α := MetricDimensionInstance) noncanonicalEdge = some (2, [(0, 1)], 1) := by
    decide
  simp only [metricDimensionSplitGraphsDec, hdec, decide_eq_true_eq]
  have h01 : (Graph (2, [(0, 1)], 1)).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hconn : (Graph (2, [(0, 1)], 1)).Connected := by
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  refine ⟨⟨⟨by decide, hconn, by decide, by decide⟩, ?_⟩, {0}, by decide, ?_⟩
  · refine ⟨Finset.univ, ?_, ?_⟩
    · intro x _ y _ hxy
      fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | exact h01 | exact h01.symm
    · intro x hx
      exact ((Finset.mem_compl.mp (Finset.mem_coe.mp hx)) (Finset.mem_univ x)).elim
  · intro u v huv
    refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
    rw [SimpleGraph.dist_comm (u := 0) (v := v)]
    have hval : ∀ x : Fin 2, (Graph (2, [(0, 1)], 1)).dist x 0 = x.val := by
      intro x
      match x with
      | ⟨0, _⟩ => exact SimpleGraph.dist_self
      | ⟨1, _⟩ => exact SimpleGraph.dist_eq_one_iff_adj.mpr h01.symm
    rw [hval u, hval v]
    exact fun h => huv (Fin.ext h)

private theorem cycleFour_not_split :
    ¬ MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs.IsSplitGraph
      (Graph cycleFour) := by
  rintro ⟨C, hC, hI⟩
  have hadj : ∀ u v : Fin 4, (Graph cycleFour).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  by_cases h0 : (0 : Fin 4) ∈ C <;> by_cases h1 : (1 : Fin 4) ∈ C <;>
    by_cases h2 : (2 : Fin 4) ∈ C <;> by_cases h3 : (3 : Fin 4) ∈ C
  · exact absurd (hC h0 h2 (by decide)) (by simp [hadj])
  · exact absurd (hC h0 h2 (by decide)) (by simp [hadj])
  · exact absurd (hC h1 h3 (by decide)) (by simp [hadj])
  · exact hI (by simp [h2]) (by simp [h3]) (by decide) ((hadj 2 3).mpr (by decide))
  · exact absurd (hC h0 h2 (by decide)) (by simp [hadj])
  · exact absurd (hC h0 h2 (by decide)) (by simp [hadj])
  · exact hI (by simp [h1]) (by simp [h2]) (by decide) ((hadj 1 2).mpr (by decide))
  · exact hI (by simp [h1]) (by simp [h2]) (by decide) ((hadj 1 2).mpr (by decide))
  · exact absurd (hC h1 h3 (by decide)) (by simp [hadj])
  · exact hI (by simp [h0]) (by simp [h3]) (by decide) ((hadj 0 3).mpr (by decide))
  · exact absurd (hC h1 h3 (by decide)) (by simp [hadj])
  · exact hI (by simp [h0]) (by simp [h3]) (by decide) ((hadj 0 3).mpr (by decide))
  · exact hI (by simp [h0]) (by simp [h1]) (by decide) ((hadj 0 1).mpr (by decide))
  · exact hI (by simp [h0]) (by simp [h1]) (by decide) ((hadj 0 1).mpr (by decide))
  · exact hI (by simp [h0]) (by simp [h1]) (by decide) ((hadj 0 1).mpr (by decide))
  · exact hI (by simp [h0]) (by simp [h1]) (by decide) ((hadj 0 1).mpr (by decide))

private theorem triangleOne_infeasible : ¬ MetricDimensionFeasible triangleOne := by
  rintro ⟨S, hScard, hres⟩
  have hAdj : ∀ u v : Fin 3, u ≠ v → (Graph triangleOne).Adj u v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first | exact (huv rfl).elim | simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hdist : ∀ u v : Fin 3, u ≠ v → (Graph triangleOne).dist u v = 1 :=
    fun u v huv => SimpleGraph.dist_eq_one_iff_adj.mpr (hAdj u v huv)
  have hle : S.card ≤ 1 := hScard
  rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨c, hSc⟩
  fin_cases c
  · obtain ⟨w, hw, hne⟩ := hres 1 2 (by decide)
    have hw0 : w = 0 := Finset.mem_singleton.mp (hSc hw)
    subst hw0
    exact hne (by rw [hdist 1 0 (by decide), hdist 0 2 (by decide)])
  · obtain ⟨w, hw, hne⟩ := hres 0 2 (by decide)
    have hw1 : w = 1 := Finset.mem_singleton.mp (hSc hw)
    subst hw1
    exact hne (by rw [hdist 0 1 (by decide), hdist 1 2 (by decide)])
  · obtain ⟨w, hw, hne⟩ := hres 0 1 (by decide)
    have hw2 : w = 2 := Finset.mem_singleton.mp (hSc hw)
    subst hw2
    exact hne (by rw [hdist 0 2 (by decide), hdist 2 1 (by decide)])

private theorem disconnectedSplit_not_conn : ¬ (Graph disconnectedSplit).Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn 0 1
  cases p with
  | cons hadj _ =>
    change (0 : Fin 2) ≠ _ ∧ _ at hadj
    simp [disconnectedSplit] at hadj

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode singleVertex).length ∧
      R (bitEncode singleVertex, w) = true) ∧
    (∃ w, w.length ≤ p.eval (bitEncode pathFour).length ∧
      R (bitEncode pathFour, w) = true) ∧
    (∃ w, w.length ≤ p.eval (bitEncode starThree).length ∧
      R (bitEncode starThree, w) = true) ∧
    (∃ w, w.length ≤ p.eval noncanonicalEdge.length ∧
      R (noncanonicalEdge, w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode emptyGraph).length →
      R (bitEncode emptyGraph, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode zeroBound).length →
      R (bitEncode zeroBound, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode boundTooLarge).length →
      R (bitEncode boundTooLarge, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode reversedEdge).length →
      R (bitEncode reversedEdge, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode selfLoop).length →
      R (bitEncode selfLoop, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode disconnectedSplit).length →
      R (bitEncode disconnectedSplit, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode cycleFour).length →
      R (bitEncode cycleFour, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode triangleOne).length →
      R (bitEncode triangleOne, w) = false) ∧
    (∀ w, w.length ≤ p.eval 0 → R ([], w) = false) ∧
    (∀ w, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  classical
  obtain ⟨p, R, hp, spec⟩ := metricDimensionSplitGraphs_mem_NP
  have rej (x : List Bool) (hx : metricDimensionSplitGraphsDec x = false) :
      ∀ w, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro w hw
    refine Bool.eq_false_iff.mpr fun h => ?_
    have ht := (spec x).mpr ⟨w, hw, h⟩
    simp [hx] at ht
  refine ⟨p, R, hp,
    (spec _).mp singleVertex_yes,
    (spec _).mp pathFour_yes,
    (spec _).mp starThree_yes,
    (spec _).mp noncanonicalEdge_yes,
    rej _ (by simp [metricDimensionSplitGraphsDec, MetricDimensionSplitGraphs.WellFormed,
      MetricDimension.WellFormed]),
    rej _ (by simp [metricDimensionSplitGraphsDec, MetricDimensionSplitGraphs.WellFormed,
      MetricDimension.WellFormed]),
    rej _ (by simp [metricDimensionSplitGraphsDec, MetricDimensionSplitGraphs.WellFormed,
      MetricDimension.WellFormed]),
    rej _ (by simp [metricDimensionSplitGraphsDec, MetricDimensionSplitGraphs.WellFormed,
      MetricDimension.WellFormed]),
    rej _ (by simp [metricDimensionSplitGraphsDec, MetricDimensionSplitGraphs.WellFormed,
      MetricDimension.WellFormed]),
    rej _ (by
      simp only [metricDimensionSplitGraphsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
      exact fun h => disconnectedSplit_not_conn h.1.1.2.1),
    rej _ (by simp [metricDimensionSplitGraphsDec, MetricDimensionSplitGraphs.WellFormed,
      cycleFour_not_split]),
    rej _ (by simp [metricDimensionSplitGraphsDec, triangleOne_infeasible]),
    rej [] (by
      have hd : bitDecode (α := MetricDimensionInstance) [] = none := rfl
      simp [metricDimensionSplitGraphsDec, hd]),
    rej [true] (by
      have hd : bitDecode (α := MetricDimensionInstance) [true] = none := rfl
      simp [metricDimensionSplitGraphsDec, hd])⟩

end CSLibExtTest.Complexity.NPComplete.MetricDimensionSplitGraphsMemNP
