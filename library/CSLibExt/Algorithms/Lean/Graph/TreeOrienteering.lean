/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Knapsack
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact budgeted orienteering on an undirected weighted tree

Return an actual walk from the root to the requested label of maximum total distinct
vertex prize. Travel length and rewards are natural numbers, with zero allowed.
-/

public section

namespace Cslib.Algorithms.Lean.TreeOrienteering

open Finset Cslib.Algorithms.Lean.TreeOrienteering.Tree

private def unique : (T : Tree) → Decidable T.Valid
  | .tip _ => isTrue trivial
  | .graft A _ B =>
    letI := unique A; letI := unique B
    inferInstanceAs (Decidable (A.Valid ∧ B.Valid ∧ Disjoint A.verts B.verts))

/-- **Maximum-prize walk with fixed endpoints.** Reject duplicate vertex labels or an
absent target. Return no tour if the budget is too small. Otherwise return the cost,
reward and original vertices following the starting root, including any returns.

Source: Buchin, Hagedoorn, Li and Rehs, [§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2),
for orienteering with distinct vertex rewards; the terminal and integral budget are fixed here. -/
def solve (T : Tree) (p : ℕ → ℕ) (t cap : ℕ) : Option Trip :=
  letI := unique T
  if T.Valid ∧ t ∈ T.verts then (table p t cap T).maxOn? Trip.gain else none

/-- **The returned route attains the global optimum.** Compare its prize against every
original-edge walk with the indicated endpoints and cost within budget, including walks
that visit an edge or vertex arbitrarily many times. A route of zero prize is still a
successful result.

Source: this attaining optimizer is proved here for the objective of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2), with an additional fixed endpoint. -/
theorem solve_spec {T : Tree} {p t cap z} (returned : solve T p t cap = some z) :
    T.Valid ∧ t ∈ T.verts ∧ T.Route T.root z.stops t z.cost ∧ z.cost ≤ cap ∧
    z.gain = ∑ x ∈ seen T.root z.stops, p x ∧
    IsGreatest {k | ∃ l c, T.Route T.root l t c ∧ c ≤ cap ∧
      k = ∑ x ∈ seen T.root l, p x} z.gain := by
  unfold solve at returned; split at returned <;> rename_i good
  · obtain ⟨v,mem⟩ := good
    have ne : table p t cap T ≠ [] := by rintro eq; simp [eq] at returned
    rw [List.maxOn?_eq_some_maxOn ne,Option.some.injEq] at returned; subst z
    obtain ⟨_,sound,cover⟩ := table_spec T v p t cap
    obtain ⟨⟨r,g⟩,budget⟩ := sound _ (List.maxOn_mem (f := Trip.gain) (h := ne))
    simp only [dest,ite_eq_left mem] at r
    refine ⟨v,mem,r,budget,g,⟨_,_,r,budget,g⟩,?_⟩; rintro _ ⟨l,c,path,time,rfl⟩
    obtain ⟨a,ma,_,reward⟩ := cover _ ((path.need_le v).trans time)
    rw [value,inter_eq_right.mpr (path.support T.root_mem).1] at reward
    exact reward.trans (List.le_apply_maxOn_of_mem (f := Trip.gain) ma)
  · cases returned

/-- **Reachability and budget are the only reasons to fail on a valid tree.** In
particular the empty walk is available when the target is the root. Input validity and
target membership are checked rather than silently interpreting a missing label as the root.

Source: decision equivalence proved here for the walk objective of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem success_iff (T : Tree) (p t cap) :
    (∃ z, solve T p t cap = some z) ↔
      T.Valid ∧ t ∈ T.verts ∧ ∃ l c, T.Route T.root l t c ∧ c ≤ cap := by
  constructor
  · rintro ⟨z,ok⟩; obtain ⟨v,m,path,within,_⟩ := solve_spec ok
    exact ⟨v,m,_,_,path,within⟩
  · rintro ⟨v,m,l,c,path,limit⟩; obtain ⟨_,_,cover⟩ := table_spec T v p t cap
    obtain ⟨z,h,_⟩ := cover _ ((path.need_le v).trans limit)
    have ne := List.ne_nil_of_mem h
    simp [solve,v,m,List.maxOn?_eq_some_maxOn ne]

/-- **Choose a shortest walk ending at a given vertex and visiting a requested set.** On a
valid tree the terminal and every request must belong to its vertex set. Under these
hypotheses the cut sum is the attainable minimum cost. Give
unit prize to each requested vertex, use its cut sum as budget, and extract a witness
that must have collected all of them.

Source: proved here for the fixed-end variant of the walk model of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem shortest_cover {T : Tree} (v : T.Valid) {t : ℕ} (terminal : t ∈ T.verts)
    (Y : Finset ℕ) (inTree : Y ⊆ T.verts) :
    IsLeast {c | ∃ l, T.Route T.root l t c ∧ Y ⊆ seen T.root l} (T.need Y t) := by
  let p (x : ℕ) := if x ∈ Y then 1 else 0
  have score (S : Finset ℕ) : ∑ x ∈ S, p x = (S ∩ Y).card := by
    simp only [p,Finset.sum_boole]; congr 1
  obtain ⟨_,sound,cover⟩ := table_spec T v p t (T.need Y t)
  obtain ⟨z,m,c,g⟩ := cover Y le_rfl
  obtain ⟨⟨path,gain⟩,_⟩ := sound z m; rw [dest,ite_eq_left terminal] at path
  rw [value,inter_eq_right.mpr inTree,score,inter_self,gain,score] at g
  have eq := Finset.eq_of_subset_of_card_le (inter_subset_right : seen T.root z.stops ∩ Y ⊆ Y) g
  have all : Y ⊆ seen T.root z.stops := eq ▸ inter_subset_left
  have bound {l c} (walk : T.Route T.root l t c) (hit : Y ⊆ seen T.root l) : T.need Y t ≤ c :=
    (T.need_mono hit t).trans (walk.need_le v)
  exact ⟨⟨_,(le_antisymm c (bound path all)) ▸ path,all⟩,fun _ ⟨_,walk,hit⟩ => bound walk hit⟩

/-- **Exact feasibility cutoff.** With valid labels and a known endpoint, an optimum
exists precisely when the budget covers the length of the unique simple path between the endpoints.
This includes closed tours and zero-length paths between distinct vertices.

Source: derived here for the fixed-end restriction of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem success_iff_distance {T : Tree} (v : T.Valid) {t} (terminal : t ∈ T.verts) (p cap) :
    (∃ z, solve T p t cap = some z) ↔ T.distance T.root t ≤ cap := by
  rw [success_iff,← T.need_empty v]; constructor
  · rintro ⟨_,_,l,c,path,budget⟩
    exact ((T.need_mono (empty_subset _) t).trans (path.need_le v)).trans budget
  · intro time; obtain ⟨⟨l,r,_⟩,_⟩ := shortest_cover v terminal ∅ (empty_subset _)
    exact ⟨v,terminal,l,_,r,time⟩

end Cslib.Algorithms.Lean.TreeOrienteering
