/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Choices
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Dedup

/-!
# Materialized frontiers for weighted paging

A row stores one actual cache, a reverse list of actual events leading to it, and the
cost already paid. Two permutations of a cache have identical continuation choices, up
to permutation. At each request retain a cheapest predecessor history for each resulting
multiset of residents; unreached configurations never enter the table.
-/

public section

namespace Cslib.Algorithms.Lean.WeightedPaging

open OfflineCaching
variable {α C : Type*}

/-- **One attained cache configuration at a request boundary.** The event list is kept
in reverse order so one more event takes one cons. The cache is a representative list,
not an eviction priority order.

Source: exact DP representation here for the fetching model of Bansal et al.,
[§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
structure Row (α C : Type*) where
  /-- **Resident original pages after this history.**

Source: demand-paging state in Bansal et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
  cache : List α
  /-- **Events from newest to oldest**, including the actual victim on each full miss.

Source: witness representation here for Bansal et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
  rev : List (CacheEvent α)
  /-- **Total price of pages fetched**, not the number or value of pages evicted.

Source: Bansal et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
  cost : C

private def key (r : Row α C) : Multiset α := r.cache

variable [DecidableEq α] [LinearOrder C]

private def selected (l : List (Row α C)) (s : Multiset α) :=
  (l.filter (fun r => decide (key r = s))).minOn? Row.cost

private theorem selected_spec {l : List (Row α C)} {s : Multiset α} (existsKey : s ∈ l.map key) :
    ∃ r, selected l s = some r ∧ r ∈ l ∧ key r = s ∧
      ∀ u ∈ l, key u = s → r.cost ≤ u.cost := by
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp existsKey
  let group := l.filter (fun r => decide (key r = s))
  have has : z ∈ group := List.mem_filter.mpr ⟨hz,decide_eq_true eq⟩
  have ne := List.ne_nil_of_mem has; let r := group.minOn Row.cost ne
  have m : r ∈ group := List.minOn_mem; obtain ⟨mem,k⟩ := List.mem_filter.mp m
  exact ⟨r,List.minOn?_eq_some_minOn ne,mem,of_decide_eq_true k,fun u h e =>
    List.apply_minOn_le_of_mem (List.mem_filter.mpr ⟨h,decide_eq_true e⟩ : u ∈ group)⟩

/-- **Keep one cheapest actual row per cache contents.** This explicitly materializes a
layer, merging neither different page identities nor merely equal-size caches. List
filtering and duplicate removal do not assume constant-time state lookup.

Source: state compression given here for weighted demand paging in Bansal et al.,
[§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
def compact (l : List (Row α C)) := (l.map key).dedup.filterMap (selected l)

/-- **Exact content and cardinality control of a compacted layer.** Its rows come from
the original candidates, no two have permutation-equivalent cache contents, and every
input row has a retained representative of the same contents at no greater cost.

Source: proved here for the exact solver for the weighted model of Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem compact_spec (l : List (Row α C)) : compact l ⊆ l ∧
    ((compact l).map (fun r => (r.cache : Multiset α))).Nodup ∧
    ∀ r ∈ l, ∃ z ∈ compact l, z.cache.Perm r.cache ∧ z.cost ≤ r.cost := by
  have keys : (compact l).map key = (l.map key).dedup := by
    let ks := (l.map key).dedup
    have aux (ss : List (Multiset α)) (ok : ss ⊆ ks) :
        (ss.filterMap (selected l)).map key = ss := by
      induction ss with
      | nil => rfl
      | cons s ss ih =>
        have h : s ∈ l.map key := List.mem_dedup.mp (ok (.head _))
        obtain ⟨r,ret,_,eq,_⟩ := selected_spec h
        simp only [List.filterMap_cons,ret,List.map_cons,eq,List.cons.injEq,true_and]
        exact ih (fun _ m => ok (.tail _ m))
    exact aux ks (fun _ h => h)
  refine ⟨?_,keys ▸ List.nodup_dedup _,?_⟩
  · intro r m; obtain ⟨s,sm,ret⟩ := List.mem_filterMap.mp m
    obtain ⟨q,e,mq,_⟩ := selected_spec (List.mem_dedup.mp sm)
    rw [e,Option.some.injEq] at ret; exact ret ▸ mq
  · intro r m; have h : key r ∈ l.map key := List.mem_map_of_mem m
    obtain ⟨q,eq,_,same,le⟩ := selected_spec h
    exact ⟨q,List.mem_filterMap.mpr ⟨_,List.mem_dedup.mpr h,eq⟩,
      Multiset.coe_eq_coe.mp same,le r m rfl⟩

variable [AddMonoid C]

private def extend (w : α → C) (s : Row α C) (e : CacheEvent α × List α) : Row α C :=
  ⟨e.2,e.1::s.rev,s.cost+charge w e.1⟩

/-- **Advance one materialized frontier by a request.** For input rows whose caches fit
capacity, enumerate legal hit/fetch/victim choices for each reachable row, append the actual
event and its charge, then retain one minimum-cost row per resulting cache.

Source: exact subset-state recurrence given here for the paging objective in Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
def advance (k : ℕ) (w : α → C) (p : α) (l : List (Row α C)) :=
  compact (l.flatMap (fun s => (choices k s.cache p).map (extend w s)))

/-- **No duplicate cache classes after an update.** Reordered lists of the same
residents occupy only one row of the advanced table.

Source: state-count invariant for the offline model of Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem advance_distinct (k : ℕ) (w : α → C) (p : α) (l : List (Row α C)) :
    ((advance k w p l).map (fun z => (z.cache : Multiset α))).Nodup := (compact_spec _).2.1

/-- **Every advanced row has an actual parent and one emitted choice.**
That choice is legal if the parent cache fits within capacity.
The row's cost and reverse history come from that same parent, not independently chosen
minima with incompatible witnesses.

Source: reconstruction proved here for Bansal et al.'s weighted paging model,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem advance_parent {k : ℕ} {w : α → C} {p : α} {l : List (Row α C)} {z}
    (m : z ∈ advance k w p l) : ∃ r ∈ l, ∃ e, (e,z.cache) ∈ choices k r.cache p ∧
      z.rev = e::r.rev ∧ z.cost = r.cost + charge w e := by
  obtain ⟨r,mr,choice⟩ := List.mem_flatMap.mp ((compact_spec _).1 m)
  obtain ⟨⟨e,d⟩,med,rfl⟩ := List.mem_map.mp choice; exact ⟨r,mr,e,med,rfl,rfl⟩

/-- **The advanced table dominates every possible one-step continuation.** Even when
the predecessor cache has a different list order, every legal event has a new row with
the same resulting residents and a price no greater than taking that event.

Source: completeness proved here using the transitions for the model of Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem advance_covers {k : ℕ} {w : α → C} {l : List (Row α C)} {r : Row α C} (mr : r ∈ l)
    {c d : List α} {e} (same : r.cache.Perm c) (step : (cacheLTS k).Tr c e d) :
    ∃ z ∈ advance k w e.request l, z.cache.Perm d ∧ z.cost ≤ r.cost + charge w e := by
  obtain ⟨c',yes,perm⟩ := choices_complete same step
  have m := List.mem_map_of_mem (f := extend w r) yes
  let inputs := l.flatMap (fun s => (choices k s.cache e.request).map (extend w s))
  have cand : extend w r (e,c') ∈ inputs := List.mem_flatMap.mpr ⟨r,mr,m⟩
  obtain ⟨z,mz,eq,le⟩ := (compact_spec inputs).2.2 _ cand
  exact ⟨z,mz,eq.trans perm,le⟩

end Cslib.Algorithms.Lean.WeightedPaging
