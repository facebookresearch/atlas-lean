/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.KneserWalkMetric
import MathlibExt.Combinatorics.SimpleGraph.KneserLovasz

open MetaMathlibExt SimpleGraph Finset

private abbrev vertex (n k : ℕ) := {S : Finset (Fin n) // S.card = k}
private abbrev existsWalk {n k : ℕ} (A B : vertex n k) (l : ℕ) :=
  ∃ p : (kneserGraph n k).Walk A B, p.length = l

-- For excess two, intersection alone does not order distances monotonically:
-- intersections of sizes 2, 3, 4, 5 give distances 3, 4, 4, 2 respectively.
private abbrev A : vertex 16 7 := ⟨{0, 1, 2, 3, 4, 5, 6}, by decide⟩
private abbrev B : vertex 16 7 := ⟨{0, 1, 7, 8, 9, 10, 11}, by decide⟩
private abbrev C : vertex 16 7 := ⟨{0, 1, 2, 7, 8, 9, 10}, by decide⟩
private abbrev D : vertex 16 7 := ⟨{0, 1, 2, 3, 7, 8, 9}, by decide⟩
private abbrev E : vertex 16 7 := ⟨{0, 1, 2, 3, 4, 7, 8}, by decide⟩
private abbrev G := kneserGraph 16 7

example : G.diam = 4 ∧ G.dist A B = 3 ∧ G.dist A C = 4 ∧ G.dist A D = 4 ∧ G.dist A E = 2 := by
  have metric := kneserGraph_dist (k := 7) (s := 2) (by decide) (by decide) (n := 16) rfl
  rw [metric A B, metric A C, metric A D, metric A E]
  exact ⟨kneserGraph_diam (k := 7) (s := 2) (by decide) (by decide) rfl,
    by decide, by decide, by decide, by decide⟩

-- The characterization also proves which pairs attain the diameter for all vertices.
example (X Y : vertex 16 7) : G.dist X Y = G.diam ↔
    (X.val ∩ Y.val).card = 3 ∨ (X.val ∩ Y.val).card = 4 := by
  have criterion := kneserGraph_dist_eq_diam_iff (k := 7) (s := 2) (by decide) (by decide) rfl X Y
  dsimp only at criterion
  rw [criterion, kneserGraph_diam (k := 7) (s := 2) (by decide) (by decide) rfl]
  change 2 < (X.val ∩ Y.val).card ∧ 2 < (X.val \ Y.val).card ↔ _
  have sum := card_sdiff_add_card_inter X.val Y.val; rw [X.prop] at sum; omega

-- The shortest odd and even walks need not agree with the unconstrained distance.
-- From A to B they have lengths 3 and 6; from A to C they have lengths 5 and 4.
example : existsWalk A B 3 ∧ ¬existsWalk A B 4 ∧ existsWalk A B 6 ∧
    ¬existsWalk A C 3 ∧ existsWalk A C 4 ∧ existsWalk A C 5 := by
  have ev := kneserGraph_even_walk_iff (k := 7) (s := 2) (by decide) (n := 16) rfl
  have od := kneserGraph_odd_walk_iff (k := 7) (s := 2) (by decide) (n := 16) rfl
  exact ⟨(od A B 1).mpr (by decide),
    fun h => (by decide : ¬(A.val \ B.val).card ≤ 2 * 2) ((ev A B 2).mp h),
    (ev A B 3).mpr (by decide),
    fun h => (by decide : ¬(A.val ∩ C.val).card ≤ 2 * 1) ((od A C 1).mp h),
    (ev A C 2).mpr (by decide), (od A C 2).mpr (by decide)⟩

example : (∃ p : G.Walk A A, p.IsCycle ∧ p.length = 9) ∧
    (∀ X (q : G.Walk X X), Odd q.length → 9 ≤ q.length) := by
  have h := kneserGraph_odd_girth (k := 7) (s := 2) (by decide) (by decide) (n := 16) rfl
  exact ⟨h.1 A, h.2⟩

-- Zero excess in KG(4,2): each vertex is adjacent only to its complement, so this graph is
-- disconnected (KG(2,1), a single edge, is connected). Only the starting vertex is reachable in
-- even length and only the complement in odd length.
private abbrev first : vertex 4 2 := ⟨{0, 1}, by decide⟩
private abbrev paired : vertex 4 2 := ⟨{2, 3}, by decide⟩
private abbrev other : vertex 4 2 := ⟨{1, 2}, by decide⟩
example : existsWalk first first 8 ∧ existsWalk first paired 9 ∧
    ¬(kneserGraph 4 2).Reachable first other := by
  have ev := kneserGraph_even_walk_iff (k := 2) (s := 0) (by decide) (n := 4) rfl
  have od := kneserGraph_odd_walk_iff (k := 2) (s := 0) (by decide) (n := 4) rfl
  refine ⟨(ev first first 4).mpr (by decide), (od first paired 4).mpr (by decide), ?_⟩
  rintro ⟨p⟩; obtain ⟨t, len | len⟩ := Nat.even_or_odd' p.length
  · have h := (ev first other t).mp ⟨p, len⟩; rw [Nat.zero_mul] at h
    exact (by decide : ¬(first.val \ other.val).card ≤ 0) h
  · have h := (od first other t).mp ⟨p, len⟩; rw [Nat.zero_mul] at h
    exact (by decide : ¬(first.val ∩ other.val).card ≤ 0) h

-- The singleton subsets form a clique, so the positive-excess formulas include
-- diameter one and odd girth three rather than diameter two.
example : (kneserGraph 7 1).diam = 1 ∧
    ∀ X, ∃ p : (kneserGraph 7 1).Walk X X, p.IsCycle ∧ p.length = 3 :=
  ⟨kneserGraph_diam (k := 1) (s := 5) (by decide) (by decide) rfl,
    (kneserGraph_odd_girth (k := 1) (s := 5) (by decide) (by decide) rfl).1⟩

-- A diameter-two graph still has adjacent pairs at distance one and the diagonal at zero.
private abbrev X : vertex 6 2 := ⟨{0, 1}, by decide⟩
private abbrev Y : vertex 6 2 := ⟨{2, 3}, by decide⟩
private abbrev Z : vertex 6 2 := ⟨{1, 2}, by decide⟩
example : (kneserGraph 6 2).dist X X = 0 ∧ (kneserGraph 6 2).dist X Y = 1 ∧
    (kneserGraph 6 2).dist X Z = 2 ∧ IsLeast (kneserGraph 6 2).oddCycleLengths 3 := by
  have h := kneserGraph_dist (k := 2) (s := 2) (n := 6) (by decide) (by decide) rfl
  rw [h X X, h X Y, h X Z]
  exact ⟨by decide, by decide, by decide, kneserGraph_isLeast_oddCycleLengths (s := 2)
    (by decide) (by decide) rfl⟩

-- The Johnson-graph and disjoint-subset Kneser models agree, including at k=0.
example (n k : ℕ) : kneserGraph n k =
    MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted.kneserGraph n k := by
  ext A B
  rw [MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted.kneserGraph_adj_iff]
  change (A ≠ B ∧ (A.val ∩ B.val).card = 0) ↔ _
  rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, and_comm]
