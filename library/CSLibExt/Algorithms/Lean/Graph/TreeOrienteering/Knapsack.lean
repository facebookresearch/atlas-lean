/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Itinerary
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Dedup

/-!
# Subtree knapsack for fixed-end tree orienteering

Build both child tables once. Merge the two costs including one or two bridge traversals, reject
over-budget candidates, and keep one maximum-prize tour for each exact travel cost before processing
the next edge. On a valid tree every row is realized by an original-edge tour from the root to the
local destination `dest`: the terminal if it lies in the subtree, the root otherwise.
-/

public section

namespace Cslib.Algorithms.Lean.TreeOrienteering

open Finset Cslib.Algorithms.Lean.TreeOrienteering.Tree

private def atCost (xs : List Trip) (k : ℕ) := xs.filter fun u => u.cost == k
private def best (xs : List Trip) (k : ℕ) :=
  ((atCost xs k).maxOn? Trip.gain).getD ⟨0,0,[]⟩
private def compress (xs : List Trip) := (xs.map Trip.cost).dedup.map (best xs)

private theorem best_at {xs : List Trip} {k} (m : k ∈ xs.map Trip.cost) :
    best xs k ∈ xs ∧ (best xs k).cost = k ∧
      ∀ a ∈ xs, a.cost = k → a.gain ≤ (best xs k).gain := by
  obtain ⟨a,ha,key⟩ := List.mem_map.mp m
  have ne := List.ne_nil_of_mem
    (show a ∈ atCost xs k from List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr key⟩)
  rw [best,List.maxOn?_eq_some_maxOn ne]; simp only [Option.getD_some]
  have mem := List.mem_filter.mp (List.maxOn_mem (xs := atCost xs k) (h := ne) (f := Trip.gain))
  exact ⟨mem.1,beq_iff_eq.mp mem.2,fun u hu eq => List.le_apply_maxOn_of_mem (f := Trip.gain)
    (show u ∈ atCost xs k from List.mem_filter.mpr ⟨hu,beq_iff_eq.mpr eq⟩)⟩

private def choices (A B : Tree) (w t : ℕ) (l r : List Trip) :=
  (if t ∈ B.verts then [] else l) ++ l.flatMap fun a => r.map (join A B w t a)

/-- **Knapsack rows indexed by the costs of generated tours.** A branch may be skipped
only if it omits the target. Among generated candidates at the same cost, keep one of
largest prize. On a valid tree, for every walk within the budget from the root to the local
destination `dest`, some row costs no more and earns at least its prize (`table_spec`). There
need not be a row at every attainable cost, since repeated detours can give valid walks at costs
absent from the table. On a tree with a repeated label a row need not be realized: grafting two
tips labeled `0` at length `0` with target `0` gives a row of cost `0` that counts the prize of
`0` twice.

Source: computed here for the walk objective of Buchin et al.,
[§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2); the terminal is fixed here. -/
def table (prize : ℕ → ℕ) (t budget : ℕ) : Tree → List Trip
  | .tip x => [⟨0,prize x,[]⟩]
  | .graft A w B =>
    let l := table prize t budget A
    let r := table prize t budget B
    compress ((choices A B w t l r).filter fun z => decide (z.cost ≤ budget))

private lemma choice_spec {A B w t l r z} : z ∈ choices A B w t l r ↔
    (t ∉ B.verts ∧ z ∈ l) ∨ ∃ a ∈ l, ∃ b ∈ r, join A B w t a b = z := by
  by_cases m : t ∈ B.verts <;> simp [choices,m]

private lemma sound {p t cap} (T : Tree) (v : T.Valid) {a} (m : a ∈ table p t cap T) :
    Realizes T p t a ∧ a.cost ≤ cap := by
  induction T generalizing a with
  | tip x =>
    obtain rfl := List.mem_singleton.mp m
    refine ⟨⟨?_,by simp [root,seen]⟩,Nat.zero_le _⟩
    have eq : dest (tip x) t = x := by by_cases h : t = x <;> simp [dest,verts,root,h]
    rw [eq]; exact .stay _
  | graft A w B hl hr =>
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
    obtain ⟨raw,bound⟩ := List.mem_filter.mp (best_at (List.mem_dedup.mp hk)).1
    refine ⟨?_,of_decide_eq_true bound⟩; rcases choice_spec.mp raw with ⟨away,h⟩ | ⟨a,ha,b,hb,eq⟩
    · exact skip_ok away (hl v.1 h).1
    · rw [← eq]; exact join_ok v.2.2 (hl v.1 ha).1 (hr v.2.1 hb).1

private lemma feed {A B w p t cap a} (m : a ∈ choices A B w t (table p t cap A) (table p t cap B))
    (budget : a.cost ≤ cap) :
    ∃ z ∈ table p t cap (graft A w B), z.cost = a.cost ∧ a.gain ≤ z.gain := by
  let raw := (choices A B w t (table p t cap A) (table p t cap B)).filter
    fun z => decide (z.cost ≤ cap)
  have inside : a ∈ raw := List.mem_filter.mpr ⟨m,decide_eq_true budget⟩
  have key := List.mem_map_of_mem (f := Trip.cost) inside; have win := best_at key
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_dedup.mpr key,rfl⟩,win.2.1,win.2.2 _ inside rfl⟩

/-- **Value of a requested set inside one component.** The summation omits requests
outside the component; travel to requested descendants may collect extra prizes en route.

Source: set-valued (not visit-counted) profit as in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
@[expose] def value (p : ℕ → ℕ) (T : Tree) (Y : Finset ℕ) := ∑ x ∈ T.verts ∩ Y, p x

private theorem value_add {A B : Tree} (dis : Disjoint A.verts B.verts) (w p Y) :
    value p (graft A w B) Y = value p A Y + value p B Y := by
  simp only [value,verts,union_inter_distrib_right]
  exact sum_union (dis.mono inter_subset_left inter_subset_left)

private lemma dominates {p t cap} (T : Tree) (v : T.Valid) (Y) (limit : T.need Y t ≤ cap) :
    ∃ z ∈ table p t cap T, z.cost ≤ T.need Y t ∧ value p T Y ≤ z.gain := by
  induction T with
  | tip x =>
    refine ⟨_,.head _,Nat.zero_le _,?_⟩
    by_cases m : x ∈ Y <;> simp [value,verts,m]
  | graft A w B hl hr =>
    rw [need_graft] at limit ⊢; rw [value_add v.2.2]
    obtain ⟨a,ma,ac,ag⟩ := hl v.1 (by omega); obtain ⟨b,mb,bc,bg⟩ := hr v.2.1 (by omega)
    by_cases omitBranch : t ∉ B.verts ∧ Disjoint Y B.verts
    · have zero : value p B Y = 0 := by
        simp [value,disjoint_iff_inter_eq_empty.mp omitBranch.2.symm]
      obtain ⟨z,m,c,g⟩ := feed (A := A) (B := B) (w := w) (choice_spec.mpr (.inl ⟨omitBranch.1,ma⟩))
        (by omega)
      exact ⟨z,m,by omega,by simpa [zero] using ag.trans g⟩
    · have add : (join A B w t a b).cost ≤ A.need Y t + B.need Y t +
          (if t ∈ B.verts then w else if Disjoint Y B.verts then 0 else 2*w) := by
        by_cases inside : t ∈ B.verts
        · simp [join,inside]; omega
        · have touch : ¬ Disjoint Y B.verts := fun h => omitBranch ⟨inside,h⟩
          simp [join,inside,touch]; omega
      obtain ⟨z,m,c,g⟩ := feed (choice_spec.mpr (.inr ⟨a,ma,b,mb,rfl⟩)) (add.trans limit)
      have gain : (join A B w t a b).gain = a.gain+b.gain := by unfold join; split <;> rfl
      exact ⟨z,m,c ▸ add,(Nat.add_le_add ag bg).trans (gain ▸ g)⟩

/-- **Knapsack invariant on a valid labeled tree.** Each row realizes its own cost and prize by a
walk from the root to the local destination `dest T t`. For every set whose cut bound fits the
budget, some row costs at most that bound and earns at least the sum of the requested in-tree
prizes, not necessarily by visiting those labels. In particular, this applies to the actual visited
set of every budget-feasible original walk from the root to the local destination.

Source: invariant and witness construction proved here for the objective in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem table_spec (T : Tree) (v : T.Valid) (p t cap) :
    ((table p t cap T).map Trip.cost).Nodup ∧
    (∀ z ∈ table p t cap T, Realizes T p t z ∧ z.cost ≤ cap) ∧
    ∀ Y, T.need Y t ≤ cap → ∃ z ∈ table p t cap T,
      z.cost ≤ T.need Y t ∧ value p T Y ≤ z.gain := by
  refine ⟨?_,fun _ m => sound T v m,dominates T v⟩; cases T with
  | tip => simp [table]
  | graft A w B =>
    let rs := (choices A B w t (table p t cap A) (table p t cap B)).filter
      fun z => decide (z.cost ≤ cap)
    change ((compress rs).map Trip.cost).Nodup
    have eq : (compress rs).map Trip.cost = (rs.map Trip.cost).dedup := by
      rw [compress,List.map_map,List.map_congr_left (g := id) (by
        intro k m; exact (best_at (List.mem_dedup.mp m)).2.1),List.map_id]
    rw [eq]; exact List.nodup_dedup _

/-- **The retained table has at most budget plus one rows per subtree.** This is a
bound on the stored frontier, not a unit-cost running-time claim for the list joins,
compression scans, or copying of route witnesses.

Source: proved here for the integer-budget algorithm; the walk objective is as in
Buchin et al., [§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem table_length_le (T : Tree) (v : T.Valid) (p t cap) :
    (table p t cap T).length ≤ cap + 1 := by
  obtain ⟨nd,sound,_⟩ := table_spec T v p t cap
  have sub : ((table p t cap T).map Trip.cost).toFinset ⊆ range (cap + 1) := by
    intro c m; obtain ⟨z,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact mem_range.mpr (Nat.lt_succ_of_le (sound z mem).2)
  simpa [List.toFinset_card_of_nodup nd] using card_le_card sub

end Cslib.Algorithms.Lean.TreeOrienteering
