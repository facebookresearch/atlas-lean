/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.OfflineCaching
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Weighted fetching on the paging transition system

Use the existing cache events and transitions: on a full miss one resident page is
replaced, and the event records its identity. It is the **requested** page's weight that
is charged. Hits have cost zero. The zero-capacity convention of `cacheLTS` serves every
request as a miss and stores nothing.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.WeightedPaging

open OfflineCaching
variable {α C : Type*}

/-- **Fetching charge of one cache event.** A miss charges the requested page, not
its victim. A hit incurs no fetch even if the page is expensive.

Source: Bansal, Coester, Kumar, Purohit and Vee, *Learning-Augmented Weighted Paging*,
[§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1), for the weighted paging model. -/
def charge [Zero C] (w : α → C) : CacheEvent α → C
  | .hit _ => 0
  | .miss p _ => w p

/-- **Weighted cost of a labeled trace.** This scores the trace's actual hit and miss
events. Its legality and requested-page sequence are checked separately.

Source: total fetching cost in Bansal et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
def bill [AddMonoid C] (w : α → C) (es : List (CacheEvent α)) := (es.map (charge w)).sum

/-- **Unit charges give the existing miss count.** This connects the weighted objective
to ordinary paging without assuming that a miss-minimizing trace minimizes weighted cost.

Source: ordinary versus weighted paging in Bansal et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem bill_unit (es : List (CacheEvent α)) : bill (fun _ => 1 : α → ℕ) es = misses es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp_all [bill,charge,misses,CacheEvent.isMiss,List.countP_cons,Nat.add_comm]

variable [DecidableEq α]

/-- **All legal single-request choices, modulo cache order.** Assume the input cache fits within
capacity. Emit a hit, an unfilled
fetch, or one full-cache miss per possible resident victim. Representatives put a fetched
page first; the existing transition system also permits permutations of the resulting cache.

Source: demand paging with fetching costs in Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1); enumeration for `cacheLTS` given here. -/
def choices (k : ℕ) (c : List α) (p : α) : List (CacheEvent α × List α) :=
  if p ∈ c then [(.hit p,c)] else if k=0 then [(.miss p none,[])] else
  if c.length < k then [(.miss p none,p::c)] else c.map (fun v => (.miss p (some v),p::c.erase v))

/-- **If the input cache fits within capacity, every emitted choice is legal.** Even at
capacity zero, the event is a miss with no victim, and the resulting cache is empty.

Source: proved here for the demand-paging model of Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1), with the transition system's zero-capacity convention. -/
theorem choices_sound {k : ℕ} {c : List α} (space : c.length ≤ k) {p : α} {e d}
    (m : (e, d) ∈ choices k c p) : e.request = p ∧ (cacheLTS k).Tr c e d := by
  unfold choices at m; split at m
  next hit => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact ⟨rfl,hit,.rfl⟩
  next miss =>
    split at m
    next zero =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact ⟨rfl,miss,.inl ⟨zero,List.length_eq_zero_iff.mp (by omega),rfl⟩⟩
    next pos =>
      split at m
      next spare =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
        exact ⟨rfl,miss,.inr ⟨spare,.rfl⟩⟩
      next full =>
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp m; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm
        exact ⟨rfl,by omega,miss,by omega,hv,.rfl⟩

/-- **Complete up to reordering both the input and output caches.** For any existing
transition, enumerating from a permutation of its start emits the *same event*, including
the same victim, with a representative of the same final contents.

Source: state identification proved here for the paging model of Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem choices_complete {k : ℕ} {c b d : List α} {e : CacheEvent α} (perm : c.Perm b)
    (step : (cacheLTS k).Tr b e d) : ∃ d', (e,d') ∈ choices k c e.request ∧ d'.Perm d := by
  have len := perm.length_eq
  cases e with
  | hit p =>
    obtain ⟨hit,eq⟩ := step
    exact ⟨c,by simp [choices,CacheEvent.request,perm.mem_iff.mpr hit],perm.trans eq.symm⟩
  | miss p victim =>
    cases victim with
    | none =>
      obtain ⟨miss,z|room⟩ := step
      · obtain ⟨rfl,rfl,rfl⟩ := z; obtain rfl := List.Perm.eq_nil perm
        exact ⟨[],by simp [choices,CacheEvent.request],.rfl⟩
      · obtain ⟨lt,eq⟩ := room; have m : p ∉ c := fun h => miss (perm.mem_iff.mp h)
        exact ⟨p::c,by simp [choices,CacheEvent.request,m,show k ≠ 0 by omega,
          show c.length < k by omega],
          (perm.cons p).trans eq.symm⟩
    | some v =>
      obtain ⟨pos,miss,full,mem,eq⟩ := step; have m : p ∉ c := fun h => miss (perm.mem_iff.mp h)
      refine ⟨p::c.erase v,?_,((perm.erase v).cons p).trans eq.symm⟩
      simp only [CacheEvent.request,choices,ite_eq_right m,ite_eq_right (Nat.ne_of_gt pos),
        ite_eq_right (show ¬ c.length < k by omega)]
      exact List.mem_map_of_mem (perm.mem_iff.mpr mem)

end Cslib.Algorithms.Lean.WeightedPaging
