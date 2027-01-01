/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Frontier
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.MinMax

/-!
# An attaining offline optimum for weighted paging

The input specifies an initially resident cache and the complete request sequence. Take a
minimum over the final reachable cache states. No forecasts or online guarantees enter
the calculation. The optimality quantifier ranges over the existing `cacheLTS` traces,
not just runs that use the same internal ordering of their cache lists.
-/

public section

namespace Cslib.Algorithms.Lean.WeightedPaging

open OfflineCaching
variable {α C : Type*} [DecidableEq α] [AddCommMonoid C] [LinearOrder C]

/-- **Frontier after a request prefix.** Assume a duplicate-free initial cache within
capacity and a cost order preserved by addition. The root represents the specified warm
or cold cache, with no charges for pages initially present. Any endpoint cache of a legal trace
has a representative at the lowest attainable cost for those contents.

Source: exact offline DP given here for Bansal et al.'s fetching-cost objective,
[§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
@[expose] def frontier (k : ℕ) (w : α → C) (c xs : List α) : List (Row α C) :=
  xs.foldl (fun l p => advance k w p l) [⟨c,[],0⟩]

private def Attains (k : ℕ) (w : α → C) (c xs : List α) (r : Row α C) :=
  (cacheLTS k).MTr c r.rev.reverse r.cache ∧ r.rev.reverse.map CacheEvent.request = xs ∧
    bill w r.rev.reverse = r.cost

private theorem sound {k : ℕ} {c : List α} (w : α → C) (nd : c.Nodup) (space : c.length ≤ k)
    (suffix : List α) (pre : List α) (l : List (Row α C)) (h : ∀ r ∈ l, Attains k w c pre r) :
    ∀ r ∈ suffix.foldl (fun l p => advance k w p l) l, Attains k w c (pre++suffix) r := by
  induction suffix generalizing l pre with
  | nil => simpa using h
  | cons p xs ih =>
    rw [List.foldl_cons,show pre ++ p::xs = (pre++[p])++xs by simp]; apply ih
    intro z mz; obtain ⟨r,mr,e,choice,rev,cost⟩ := advance_parent mz
    obtain ⟨trace,requests,price⟩ := h r mr
    have room := (cacheLTS_mtr_valid trace nd space).2
    obtain ⟨req,step⟩ := choices_sound room choice
    unfold Attains; rw [rev,List.reverse_cons]; refine ⟨Cslib.LTS.MTr.stepR _ trace step,?_,?_⟩
    · simp [requests,req]
    · rw [cost,← price]; simp [bill]

variable [IsOrderedAddMonoid C]

private theorem covers (w : α → C) {k : ℕ} {b d : List α} {es : List (CacheEvent α)}
    (trace : (cacheLTS k).MTr b es d) (l : List (Row α C)) (r : Row α C) (mr : r ∈ l)
    (same : r.cache.Perm b) :
    ∃ z ∈ (es.map CacheEvent.request).foldl (fun l p => advance k w p l) l,
      z.cache.Perm d ∧ z.cost ≤ r.cost + bill w es := by
  induction trace generalizing l r with
  | refl => exact ⟨r,mr,same,by simp [bill]⟩
  | @stepL s e c es d step _ ih =>
    obtain ⟨u,mu,eq,le⟩ := advance_covers (w := w) mr same step
    obtain ⟨z,mz,final,cost⟩ := ih _ u mu eq
    refine ⟨z,mz,final,cost.trans ?_⟩
    simpa [bill,add_assoc] using add_le_add_left le (bill w es)

/-- **Optimality separately for every endpoint cache.** Assume a cost order preserved by addition.
Fix the same duplicate-free initial cache within capacity and the same request list for all
traces. Every final row realizes its
price by its returned history. Conversely, any legal trace is represented with the same
final cache up to permutation and with no greater cost. This remains true with repeated
requests and tied or zero prices.

Source: endpoint refinement proved here for weighted paging in Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem frontier_spec (k : ℕ) (w : α → C) (c xs : List α) (nd : c.Nodup) (space : c.length ≤ k) :
    (∀ r ∈ frontier k w c xs, (cacheLTS k).MTr c r.rev.reverse r.cache ∧
      r.rev.reverse.map CacheEvent.request = xs ∧ bill w r.rev.reverse = r.cost) ∧
    ∀ es d, (cacheLTS k).MTr c es d → es.map CacheEvent.request = xs →
      ∃ r ∈ frontier k w c xs, r.cache.Perm d ∧ r.cost ≤ bill w es := by
  constructor
  · exact sound w nd space xs [] _ (by
      intro r m; obtain rfl := List.mem_singleton.mp m; exact ⟨.refl,rfl,rfl⟩)
  · rintro es d tr rfl
    obtain ⟨z,mz,s,le⟩ := covers w tr [⟨c,[],0⟩] ⟨c,[],0⟩ (.head _) (.refl _)
    exact ⟨z,mz,s,by simpa using le⟩


/-- **Exact conditional value of every reached final cache.** Assume a cost order preserved by
addition. For the same duplicate-free initial cache within capacity and the same request list,
the frontier has one
row per permutation class of residents. For each row the saved price is least over all
traces ending in that cache class, not merely the global optimum after forgetting the
terminal residents. This also prices a prescribed terminal cache if it is reachable.

Source: conditional optimum proved here for Bansal et al.'s weighted fetch model,
[§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem endpoint_values (k : ℕ) (w : α → C) (c xs : List α) (nd : c.Nodup) (room : c.length ≤ k) :
    let rows := frontier k w c xs
    (rows.map (fun z => (z.cache : Multiset α))).Nodup ∧ ∀ r ∈ rows,
      IsLeast {v | ∃ es d, (cacheLTS k).MTr c es d ∧ es.map CacheEvent.request = xs ∧
        d.Perm r.cache ∧ bill w es = v} r.cost := by
  have unique : ((frontier k w c xs).map (fun z => (z.cache : Multiset α))).Nodup := by
    cases xs using List.reverseRecOn with
    | nil => simp [frontier]
    | append_singleton pre p =>
      simp only [frontier,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact advance_distinct ..
  obtain ⟨sound,all⟩ := frontier_spec k w c xs nd room; refine ⟨unique,?_⟩
  intro r mr; obtain ⟨tr,req,price⟩ := sound r mr
  refine ⟨⟨_,_,tr,req,.refl _,price⟩,?_⟩; rintro _ ⟨es,d,legal,seq,perm,rfl⟩
  obtain ⟨z,mz,same,le⟩ := all _ _ legal seq
  have eq := List.inj_on_of_nodup_map unique mz mr (Multiset.coe_eq_coe.mpr (same.trans perm))
  exact eq ▸ le

/-- **Exact offline fetching cost, chronological events, and final cache.** Compare traces for
the same start and request list, with a cost order preserved by addition. Each miss
event identifies the requested page and an actual victim when space must be freed. Reject
malformed initial lists (duplicate residents or more than capacity). Capacity zero is not
malformed: from the empty cache every request incurs its fetch cost and nothing is stored.

Source: Bansal et al., [§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1), for weighted paging;
the offline witness and the zero-capacity convention use the existing cache system. -/
def solve (k : ℕ) (w : α → C) (c xs : List α) : Option (C × List (CacheEvent α) × List α) :=
  if c.Nodup ∧ c.length ≤ k then
    ((frontier k w c xs).minOn? Row.cost).map (fun z => (z.cost,z.rev.reverse,z.cache))
  else none

/-- **Global weighted optimum against all legal traces.** Assume a cost order preserved by
addition and compare traces for the same start and request list. The returned events realize
the requested pages in order on the existing transition system and their bill is least
among all legal ways of serving them, with any final cache. The first equivalence tells
exactly when the input is accepted, even for empty sequences or capacity zero.

Source: exact offline benchmark constructed here for Bansal et al.,
[§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem solve_spec (k : ℕ) (w : α → C) (c xs : List α) :
    ((solve k w c xs).isSome ↔ c.Nodup ∧ c.length ≤ k) ∧
    ∀ v es d, solve k w c xs = some (v, es, d) → (cacheLTS k).MTr c es d ∧
      es.map CacheEvent.request = xs ∧ bill w es = v ∧
      IsLeast {t | ∃ events final, (cacheLTS k).MTr c events final ∧
        events.map CacheEvent.request = xs ∧ bill w events = t} v := by
  by_cases valid : c.Nodup ∧ c.length ≤ k
  · obtain ⟨ok,all⟩ := frontier_spec k w c xs valid.1 valid.2
    have legal := (furthestInFuture_legal k xs c valid.1 valid.2).1
    obtain ⟨_,m,_,_⟩ := all _ _ legal (furthestInFuture_requests k xs c valid.1 valid.2)
    let l := frontier k w c xs; have ne : l ≠ [] := List.ne_nil_of_mem m
    let z := l.minOn Row.cost ne; have inL : z ∈ l := List.minOn_mem
    have ret : solve k w c xs = some (z.cost,z.rev.reverse,z.cache) := by
      rw [solve,ite_eq_left valid,List.minOn?_eq_some_minOn ne]; rfl
    obtain ⟨trace,seq,price⟩ := ok _ inL
    refine ⟨⟨fun _ => valid,fun _ => ret ▸ rfl⟩,?_⟩; intro v es d eq; rw [ret] at eq; cases eq
    refine ⟨trace,seq,price,⟨_,_,trace,seq,price⟩,?_⟩; rintro _ ⟨es,d,tr,req,rfl⟩
    obtain ⟨q,h,_,le⟩ := all es d tr req
    exact (List.apply_minOn_le_of_mem (f := Row.cost) h).trans le
  · have ret : solve k w c xs = none := by rw [solve,ite_eq_right valid]
    simp only [ret,Option.isSome_none,Bool.false_eq_true,valid,iff_self,reduceCtorEq,
      IsEmpty.forall_iff,forall_const,and_self]

/-- **Belady's optimum is recovered for unit weights.** The miss counts agree with the
existing furthest-in-future manager; the chosen victims or final caches need not agree.
This is a specialization, not an extension of Belady's rule to unequal fetching costs.

Source: the unit-cost optimality and the distinction from weighted paging in Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1), using the existing furthest-in-future theorem. -/
theorem unit_optimum {k : ℕ} {c xs : List α} {v es d}
    (ret : solve k (fun _ => 1 : α → ℕ) c xs = some (v, es, d)) :
    v = misses (furthestInFuture k xs c).1 := by
  obtain ⟨valid,correct⟩ := solve_spec k (fun _ => 1 : α → ℕ) c xs
  obtain ⟨nd,room⟩ := valid.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)
  obtain ⟨tr,seq,price,least⟩ := correct _ _ _ ret
  have h := furthestInFuture_legal k xs c nd room
  have order := furthestInFuture_requests k xs c nd room
  refine le_antisymm (least.2 ⟨_,_,h.1,order,bill_unit _⟩) ?_
  exact (furthestInFuture_misses_le k xs c nd room es d tr seq).trans_eq
    ((bill_unit es).symm.trans price)

end Cslib.Algorithms.Lean.WeightedPaging
