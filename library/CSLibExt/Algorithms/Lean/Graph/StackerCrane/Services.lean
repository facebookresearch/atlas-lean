/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Closure
public import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Cyclic
public import MathlibExt.Data.List.FirstMarkedSplit
public import Mathlib.Data.Finset.Sort

/-!
# Service order and expansion to original mixed-graph moves

A state specifies a last service ID, a set of still-designated service IDs and the tail
of a fixed first service as the return point. Choose the next designated ID, append a
shortest actual path to its tail, traverse it and continue. Other required IDs may be
used as deadheads without being deleted from that state. Completeness follows by cutting
arbitrary competitors at their first still-required occurrence rather than assuming that
each service ID occurs exactly once in the walk.
-/

public section
namespace Cslib.Algorithms.Lean.StackerCrane

/-- **Residual routing objective.** `Residual M anchor last K c` holds when `c` is a walk from the
head of `last` to the tail of `anchor` and every move of `K` occurs in `c`.

Source: service-order reduction for the repository's at-least-once specification, proved here. -/
@[expose] def Residual (M : Catalog) (anchor last : Id M) (K : Finset (Id M)) (c : List (Id M)) :=
  Walk M (dst M last) (src M anchor) c ∧ Covers K c

-- No fabricated connector replaces an unreachable pair of endpoints.
/-- **One service-order update with route reconstruction.** `advance M connect prior K last`
collects, for each `i ∈ K` in increasing order for which `connect last i = some p` and
`prior (K.erase i) i = some q`, the list `p ++ i :: q`, and returns the first one of least total
charge (via `pick`), or `none` if there is none.

Source: witness-carrying recurrence developed here. -/
@[expose] def advance (M : Catalog) (connect : Id M → Id M → Option (List (Id M)))
    (prior : Finset (Id M) → Id M → Option (List (Id M))) (K : Finset (Id M)) (last : Id M) :=
  pick M (K.sort.filterMap fun i => do
    let p ← connect last i; let q ← prior (K.erase i) i
    return p ++ i::q)

-- Sound alternatives realize an original walk. For completeness, replace the prefix before a
-- competitor's first remaining service by a cheapest connector, then use the smaller residual
-- state. No triangle inequality on the raw move prices and no reachability between arbitrary
-- vertices are assumed.
/-- **The service-order recurrence is exact.** If `K` is nonempty, each `conn a b` is a cheapest
walk from the head of `a` to the tail of `b` (or `none` when there is none), and for each `i ∈ K`
the entry `prior (K.erase i) i` is a cheapest walk from the head of `i` to the tail of `anchor`
traversing every move of `K.erase i` (or `none` when there is none), then
`advance M conn prior K last` is a cheapest walk from the head of `last` to the tail of `anchor`
traversing every move of `K`, or `none` when there is none.

Source: cut-and-replace argument proved here. -/
theorem advance_spec {M anchor last K} (marked : K.Nonempty)
    {conn : Id M → Id M → Option (List (Id M))} {prior}
    (shortest : ∀ a b, Best (Walk M (dst M a) (src M b)) (conn a b))
    (ih : ∀ i ∈ K, Best (Residual M anchor i (K.erase i)) (prior (K.erase i) i)) :
    Best (Residual M anchor last K) (advance M conn prior K last) := by
  let offer (i : Id M) := do
    let p ← conn last i; let q ← prior (K.erase i) i; return p ++ i :: q
  let ls := K.sort.filterMap offer; have selected := pick_spec M ls
  constructor
  · intro c ret; obtain ⟨i,mi,ok⟩ := List.mem_filterMap.mp (selected.1 _ ret)
    have mark : i ∈ K := (K.mem_sort (· ≤ ·)).mp mi
    obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q,hq,expand⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl : p ++ i::q = c := Option.some.inj expand
    have pre := (shortest last i).1 p hp; obtain ⟨walk,cv⟩ := (ih i mark).1 q hq
    refine ⟨(walk_append _ _).mpr ⟨src M i,pre,congrArg (List.cons (src M i)) walk⟩,?_⟩
    intro j mj; apply List.mem_append_right; by_cases same : j = i
    · simp [same]
    · exact .tail _ (cv j (Finset.mem_erase.mpr ⟨same,mj⟩))
  · rintro c ⟨walk,cv⟩
    obtain ⟨i,mi,p,q,rfl,_,rest⟩ := List.exists_first_mark_split c marked cv
    obtain ⟨v,front,back⟩ := (walk_append _ _).mp walk
    obtain ⟨eq,after⟩ := List.cons.inj back; rw [eq] at front
    obtain ⟨p',hp,leP⟩ := (shortest last i).2 p front
    obtain ⟨q',hq,leQ⟩ := (ih i mi).2 q ⟨after,rest⟩
    have mem : p' ++ i::q' ∈ ls := List.mem_filterMap.mpr
      ⟨i,(K.mem_sort (· ≤ ·)).mpr mi,by simp [offer,hp,hq]⟩
    obtain ⟨r,ret,le⟩ := selected.2 _ mem; refine ⟨r,ret,le.trans ?_⟩
    rw [charge_append,charge_append]; exact Nat.add_le_add leP (Nat.add_le_add_left leQ _)

end Cslib.Algorithms.Lean.StackerCrane
