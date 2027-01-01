/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BareSubgraphs

/-! Tests for the two kinds of maximal bare path. -/

open SimpleGraph BareSubgraphs

-- StatMech.Onsager.ons_isPath_eq_of_edges_toFinset_eq gives this via edge membership,
-- but MathlibExtTest cannot import PhyslibExt.
private theorem toSubgraph_ne_of_ne {V : Type*} {G : SimpleGraph V} {x y : V} {a b : G.Walk x y}
    (ha : a.IsPath) (hb : b.IsPath) (hne : a ≠ b) : a.toSubgraph ≠ b.toSubgraph := by
  intro heq
  apply hne
  have hs : a.edges ⊆ b.edges := by
    intro e he
    rwa [← b.mem_edges_toSubgraph, ← heq, a.mem_edges_toSubgraph]
  clear heq hne
  induction a with
  | nil => exact (Walk.isPath_iff_nil.mp hb).eq_nil.symm
  | @cons x u y h p ih =>
    cases b with
    | nil => exact (Walk.isPath_iff_nil.mp ha).eq_nil
    | @cons _ v _ g q =>
      have huv : u = v := by
        simpa using hb.eq_snd_of_mem_edges (w := u) (hs (by simp))
      subst v
      have hnot := (List.nodup_cons.mp ha.edges_nodup).1
      refine congrArg (Walk.cons h) (ih ((Walk.cons_isPath_iff ..).mp ha).1
        ((Walk.cons_isPath_iff ..).mp hb).1 ?_)
      intro e he
      exact (List.mem_cons.mp (hs (List.mem_cons_of_mem _ he))).resolve_left
        (fun heq ↦ hnot (heq ▸ he))

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}

-- A single edge needs no internal vertices.
example (e : G.Adj x y) (hx : branch G x) (hy : branch G y) : maximal G e.toWalk.toSubgraph := by
  have h : straight G e.toWalk := by
    refine ⟨e.ne, hx, hy, by simp, e.isPath_toWalk, ?_⟩
    intro z hz hzx hzy
    simp [hzx, hzy] at hz
  obtain ⟨_, _, _, _, hm⟩ := (rules G).2.1 x y _ h
  exact hm

-- Distinct walks, without assuming their subgraphs differ.
example {a b : G.Walk x y} (ha : straight G a) (hb : straight G b) (h : a ≠ b) :
    maximal G a.toSubgraph ∧ maximal G b.toSubgraph ∧ a.toSubgraph ≠ b.toSubgraph := by
  apply (rules G).2.2.2 x y a b ha hb
  obtain ⟨_, _, _, _, pa, _⟩ := ha
  obtain ⟨_, _, _, _, pb, _⟩ := hb
  exact toSubgraph_ne_of_ne pa pb h

example : ¬returning G (.nil : G.Walk x x) := by simp [returning]

-- In a triangle with a pendant edge, only the attachment vertex has ambient degree three.
private def triangleWithLeaf : SimpleGraph (Fin 4) :=
  fromRel fun i j ↦ i = 0 ∨ i = 1 ∧ j = 2

private instance : DecidableRel triangleWithLeaf.Adj := by
  unfold triangleWithLeaf fromRel
  infer_instance

private def triangle : triangleWithLeaf.Walk 0 0 :=
  .cons (show triangleWithLeaf.Adj 0 1 by decide)
    (.cons (show triangleWithLeaf.Adj 1 2 by decide) (.cons (by decide) .nil))

example : maximal triangleWithLeaf triangle.toSubgraph := by
  have h : returning triangleWithLeaf triangle := by
    refine ⟨by unfold branch; decide, by decide, ?_, by decide⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    decide
  obtain ⟨_, _, _, _, _, hm⟩ := (rules triangleWithLeaf).2.2.1 _ _ h
  exact hm
