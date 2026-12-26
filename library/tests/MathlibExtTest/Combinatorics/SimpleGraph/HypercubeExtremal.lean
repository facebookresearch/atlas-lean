/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal

namespace SimpleGraph

/-- `Q_0`: no adjacency. -/
example (x y : Fin 0 → Bool) : ¬ (hypercubeGraph 0).Adj x y :=
  hypercubeGraph_zero_not_adj x y

/-- `Q_1`: the constant-`true` and constant-`false` vertices are adjacent. -/
example : (hypercubeGraph 1).Adj (fun _ => true) (fun _ => false) :=
  hypercubeGraph_one_adj

/-- Adjacency characterization unfolds to unique differing coordinate. -/
example (n : ℕ) (x y : Fin n → Bool) :
    (hypercubeGraph n).Adj x y ↔ ∃! i, x i ≠ y i :=
  hypercubeGraph_adj n x y

/-- No vertex is adjacent to itself. -/
example (n : ℕ) (x : Fin n → Bool) : ¬ (hypercubeGraph n).Adj x x := by
  simp

/-- `Q_0` has an empty edge set. -/
example : (hypercubeGraph 0).edgeSet = ∅ :=
  hypercubeGraph_zero_edgeSet

/-- Subgraphs of `Q_n` satisfy the ambient edge-count bound. -/
example (n : ℕ) (S : Subgraph (hypercubeGraph n)) :
    S.edgeSet.ncard ≤ (hypercubeGraph n).edgeSet.ncard :=
  hypercubeGraph_subgraph_edgeSet_ncard_le n S

/-- Boundary value: extremal number over `Q_0` vanishes. -/
example {W : Type*} (H : SimpleGraph W) : hypercubeTuranNumber 0 H = 0 :=
  hypercubeTuranNumber_zero H

/-- General bound: the extremal number never exceeds the edges of `Q_n`. -/
example (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    hypercubeTuranNumber n H ≤ (hypercubeGraph n).edgeSet.ncard :=
  hypercubeTuranNumber_le_edgeSet_ncard n H

/-- Lower bound at a concrete bottom subgraph. -/
example (n : ℕ) :
    (⊥ : Subgraph (hypercubeGraph n)).edgeSet.ncard ≤
      hypercubeTuranNumber n (completeGraph (Fin 2)) :=
  le_hypercubeTuranNumber n (⊥ : Subgraph (hypercubeGraph n))
    (by exact free_bot (by simp))

/-- Lower bound over `Q_0`: every eligible subgraph counts into the maximum. -/
example {W : Type*} {H : SimpleGraph W} (S : Subgraph (hypercubeGraph 0))
    (hfree : H.Free S.coe) : S.edgeSet.ncard ≤ hypercubeTuranNumber 0 H :=
  le_hypercubeTuranNumber 0 S hfree

/-- Attainment at `n = 1` for the concrete forbidden graph. -/
example :
    ∃ S : Subgraph (hypercubeGraph 1),
      (completeGraph (Fin 2)).Free S.coe ∧
        S.edgeSet.ncard = hypercubeTuranNumber 1 (completeGraph (Fin 2)) :=
  exists_attains_hypercubeTuranNumber 1
    ⟨(⊥ : Subgraph (hypercubeGraph 1)), by exact free_bot (by simp)⟩

end SimpleGraph

namespace SimpleGraph

open Finset
open scoped Sym2

private def q300 : Finset (Sym2 (Fin 3 → Bool)) :=
  {s(![false, false, false], ![true, false, false]),
   s(![false, true, true], ![true, true, true]),
   s(![false, false, false], ![false, true, false]),
   s(![false, false, false], ![false, false, true]),
   s(![true, true, false], ![true, true, true])}

-- The middle coordinate gives one edge of color (0,0); the end coordinates give two each.
private theorem q300_edges : (hypercubeParitySubgraph 3 (0, 0)).edgeSet = ↑q300 := by
  ext e
  induction e using Sym2.ind with
  | mk x y =>
    rw [mem_edgeSet, hypercubeParitySubgraph_adj]
    change _ ↔ s(x, y) ∈ q300
    revert x y
    decide +kernel

private theorem q300_edge_count : (hypercubeParitySubgraph 3 (0, 0)).edgeSet.ncard = 5 := by
  rw [q300_edges, Set.ncard_coe_finset]
  decide +kernel

-- In this concrete class there are too few edges for a hexagon, independently of the theorem.
example : (cycleGraph 6).Free (hypercubeParitySubgraph 3 (0, 0)) := by
  classical
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective f.toHom.mapEdgeSet
    (Hom.mapEdgeSet.injective f.toHom f.injective)
  have hcycle : (cycleGraph 6).edgeFinset.card = 6 := by decide +kernel
  have hcard : Fintype.card (hypercubeParitySubgraph 3 (0, 0)).edgeSet = 5 := by
    rw [card_edgeSet, ← Set.ncard_coe_finset, coe_edgeFinset, q300_edge_count]
  rw [card_edgeSet, hcycle, hcard] at h
  omega

-- The constant vertices of Q₁ form its only edge. This checks the ambient edge count.
example : (hypercubeGraph 1).edgeSet.ncard = 1 := by
  have h : (hypercubeGraph 1).edgeSet =
      (↑({s((fun _ => false), (fun _ => true))} : Finset (Sym2 (Fin 1 → Bool))) : Set _) := by
    ext e
    induction e using Sym2.ind with
    | mk x y =>
      rw [mem_edgeSet, hypercubeGraph_adj]
      change _ ↔ s(x, y) ∈ ({s((fun _ => false), (fun _ => true))} : Finset (Sym2 _))
      have hu : (∃! i : Fin 1, x i ≠ y i) ↔ x 0 ≠ y 0 := by
        constructor
        · rintro ⟨i, hi, -⟩
          rwa [Subsingleton.elim i 0] at hi
        · intro hi
          exact ⟨0, hi, fun i _ => Subsingleton.elim i 0⟩
      rw [hu]
      clear hu
      revert x y
      decide +kernel
  rw [h, Set.ncard_coe_finset, card_singleton]

open MathlibExt.GraphTheory.HypercubeHexagonFreeErdosProblem666Wanted in
example : ¬ denseHypercubeSubgraphContainsHexagon :=
  denseHypercubeSubgraphContainsHexagon_refuted

end SimpleGraph
