/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Nat

/-!
# Free eviction and the lazy optimal trace

At positive capacity a more permissive pager may discard residents early, even the page
just served. It still cannot prefetch, and the requested page must fit *during service*,
not just afterwards. If the cost order is preserved by addition, it cannot beat the solver
for nonnegative fetching weights: a lazy cache can always keep a superset of its remaining
pages at no greater cost.
-/

public section

namespace Cslib.Algorithms.Lean.WeightedPaging
open OfflineCaching Finset
variable {α C : Type*} [DecidableEq α] [AddCommMonoid C]

/-- **Trace allowing voluntary free evictions.** After serving `p` the next retained set
can be any subset of the old cache plus `p`. Counting the union of the retained pages and
`p` against capacity disallows bypassing a full cache without making room for the fetch.
The page may then be discarded. Only a miss on the old cache incurs `w p`.

Source: positive-capacity extension considered here of the weighted fetching model in
Bansal et al., [§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
inductive FreeTrace (k : ℕ) (w : α → C) : Finset α → List α → C → Prop where
  /-- **No requests incur no cost.**

Source: empty trace convention here for Bansal et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
  | nil (s) : FreeTrace k w s [] 0
  /-- **One demand fetch and arbitrary discards, then the remaining requests.**

Source: free-discard model here based on Bansal et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
  | cons {s d p xs v} (noPrefetch : d ⊆ insert p s) (fits : (insert p d).card ≤ k)
    (rest : FreeTrace k w d xs v) : FreeTrace k w s (p::xs) ((if p ∈ s then 0 else w p)+v)

variable [LinearOrder C] [IsOrderedAddMonoid C]

omit [IsOrderedAddMonoid C] in
private theorem shadowStep {k : ℕ} (w : α → C) (nonneg : ∀ p, 0 ≤ w p) {c : List α}
    (nd : c.Nodup) (space : c.length ≤ k) {s d : Finset α} {p : α} (inc : s ⊆ c.toFinset)
    (noFetch : d ⊆ insert p s) (fits : (insert p d).card ≤ k) :
    ∃ e c', (cacheLTS k).Tr c e c' ∧ e.request = p ∧ d ⊆ c'.toFinset ∧
      charge w e ≤ if p ∈ s then 0 else w p := by
  have sub : d ⊆ insert p c.toFinset := noFetch.trans (insert_subset_insert _ inc)
  by_cases hit : p ∈ c
  · have dp : d ⊆ c.toFinset := by simpa [List.mem_toFinset.mpr hit] using sub
    refine ⟨.hit p,c,⟨hit,.rfl⟩,rfl,dp,?_⟩; by_cases m : p ∈ s <;> simp [charge,m,nonneg]
  · have ns : p ∉ s := fun hp => hit (List.mem_toFinset.mp (inc hp))
    have price : charge w (.miss p (α := α) none) = (if p ∈ s then 0 else w p) := by
      simp [charge,ns]
    by_cases spare : c.length < k
    · exact ⟨.miss p none,p::c,⟨hit,.inr ⟨spare,.rfl⟩⟩,rfl,by simpa using sub,price.le⟩
    · have full : c.length = k := by omega
      obtain ⟨v,mem,absent⟩ : ∃ v ∈ c, v ∉ d := by
        by_contra! all
        have inc' : c.toFinset ⊆ d := fun x hx => all x (List.mem_toFinset.mp hx)
        have cmp := card_le_card (insert_subset_insert p inc')
        rw [card_insert_of_notMem (by simpa using hit),List.toFinset_card_of_nodup nd,full] at cmp
        omega
      have keep : d ⊆ (p::c.erase v).toFinset := by
        intro x hx; rcases mem_insert.mp (sub hx) with rfl|m
        · simp
        · have nv : x ≠ v := fun eq => absent (eq ▸ hx)
          exact List.mem_toFinset.mpr (.tail _
            ((List.mem_erase_of_ne nv).mpr (List.mem_toFinset.mp m)))
      exact ⟨.miss p (some v),p::c.erase v,⟨by have := List.length_pos_of_mem mem; omega,
        hit,full,mem,.rfl⟩,rfl,keep,price.le⟩

/-- **A lazy demand trace shadows any voluntary-eviction strategy.** Assume the cost order
is preserved by addition. Start from a valid cache containing at least the competitor's
initial pages. The resulting existing cache-system trace can serve the same requests at no
greater total cost. The assertion requires nonnegative charges: extra voluntary misses need
not be harmless for signed costs.

Source: exchange argument proved here for the weighted fetching objective in Bansal
et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem shadow {k : ℕ} {w : α → C} (nonneg : ∀ p, 0 ≤ w p) {s xs v}
    (history : FreeTrace k w s xs v) {c : List α} (nd : c.Nodup) (space : c.length ≤ k)
    (inc : s ⊆ c.toFinset) : ∃ es d, (cacheLTS k).MTr c es d ∧
      es.map CacheEvent.request = xs ∧ bill w es ≤ v := by
  induction history generalizing c with
  | nil => exact ⟨[],c,.refl,rfl,le_rfl⟩
  | cons noFetch fits _ ih =>
    obtain ⟨e,d,st,req,keep,price⟩ := shadowStep w nonneg nd space inc noFetch fits
    obtain ⟨nd',room⟩ := cacheLTS_mtr_valid (Cslib.LTS.MTr.single _ st) nd space
    obtain ⟨es,z,tr,map,le⟩ := ih nd' room keep
    refine ⟨e::es,z,.stepL st tr,by simp [req,map],?_⟩
    simpa [bill] using add_le_add price le

omit [LinearOrder C] [IsOrderedAddMonoid C] in
private theorem ordinary_free {k : ℕ} (positive : 0 < k) (w : α → C) {c d : List α} {es}
    (tr : (cacheLTS k).MTr c es d) (nd : c.Nodup) (room : c.length ≤ k) :
    FreeTrace k w c.toFinset (es.map CacheEvent.request) (bill w es) := by
  induction tr with
  | refl => exact .nil _
  | @stepL c e b es d step _ ih =>
    obtain ⟨nd',cap⟩ := cacheLTS_mtr_valid (Cslib.LTS.MTr.single _ step) nd room
    have resident := request_mem_of_tr positive step
    have fits : (insert e.request b.toFinset).card ≤ k := by
      simp [List.mem_toFinset.mpr resident,List.toFinset_card_of_nodup nd',cap]
    have info : b.toFinset ⊆ insert e.request c.toFinset ∧
        charge w e = (if e.request ∈ c.toFinset then 0 else w e.request) := by
      cases e with
      | hit p =>
        obtain ⟨hit,perm⟩ := step; exact ⟨fun x hx => mem_insert_of_mem (List.mem_toFinset.mpr
          (perm.mem_iff.mp (List.mem_toFinset.mp hx))),by simp [charge,CacheEvent.request,hit]⟩
      | miss p victim =>
        cases victim with
        | none =>
          obtain ⟨miss,z|⟨_,perm⟩⟩ := step
          · omega
          · refine ⟨?_,by simp [charge,CacheEvent.request,miss]⟩
            intro x hx; simpa [CacheEvent.request] using perm.mem_iff.mp (List.mem_toFinset.mp hx)
        | some u =>
          obtain ⟨_,miss,_,_,perm⟩ := step; refine ⟨?_,by simp [charge,CacheEvent.request,miss]⟩
          intro x hx; rcases List.mem_cons.mp (perm.mem_iff.mp (List.mem_toFinset.mp hx)) with rfl|m
          · simp [CacheEvent.request]
          · exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_of_mem_erase m))
    change FreeTrace k w c.toFinset (e.request :: _) (charge w e + bill w es)
    rw [info.2]; exact .cons info.1 fits (ih nd' cap)

/-- **Even free discards cannot improve a positive-capacity optimum.** Assume the cost order
is preserved by addition, and start from a duplicate-free cache within the positive capacity.
With nonnegative weights, the minimum for the existing trace system is attained and least also
among all schedules that serve the same requests from the same pages and are allowed to throw
away extra pages for free. In particular this includes an immediate discard after a miss, but
not a bypass that leaves no service slot.

Source: equality of model optima proved here for the weighted paging objective in
Bansal et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem least_free {k : ℕ} (positive : 0 < k) {w : α → C} (nonneg : ∀ p, 0 ≤ w p)
    {c xs : List α} {v es d} (ret : solve k w c xs = some (v, es, d)) :
    IsLeast {t | FreeTrace k w c.toFinset xs t} v := by
  obtain ⟨valid,spec⟩ := solve_spec k w c xs
  obtain ⟨nd,cap⟩ := valid.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)
  obtain ⟨tr,seq,price,optimal⟩ := spec _ _ _ ret
  refine ⟨seq ▸ price ▸ ordinary_free positive w tr nd cap,?_⟩; intro z hist
  obtain ⟨f,cache,legal,req,le⟩ := shadow nonneg hist nd cap Subset.rfl
  exact (optimal.2 ⟨f,cache,legal,req,rfl⟩).trans le


omit [LinearOrder C] [IsOrderedAddMonoid C] in
private theorem free_grow {k h : ℕ} (larger : k ≤ h) {w : α → C} {s xs v}
    (trace : FreeTrace k w s xs v) : FreeTrace h w s xs v := by
  induction trace with
  | nil => exact .nil _
  | cons inc fit _ ih => exact .cons inc (fit.trans larger) ih

/-- **More slots and a superset of the initial residents cannot increase optimum cost.**
Assume the cost order is preserved by addition. Both capacities are positive, each initial
cache is duplicate-free and within its capacity, and the two request lists are identical.
The comparison holds for nonnegative weights. Initial caches may be ordered differently, and
the larger-cache solver may pick a completely different eviction history.

Source: resource monotonicity for the offline objective proved here in the weighted
fetching model of Bansal et al., [§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem resource_mono {k h : ℕ} (positive : 0 < k) (larger : k ≤ h) {w : α → C}
    (nonneg : ∀ p, 0 ≤ w p) {a b xs : List α} (warm : a.toFinset ⊆ b.toFinset)
    {v z ea eb da db} (small : solve k w a xs = some (v, ea, da))
    (big : solve h w b xs = some (z, eb, db)) : z ≤ v := by
  have smallRun := (least_free positive nonneg small).1
  obtain ⟨valid,spec⟩ := solve_spec h w b xs
  obtain ⟨nd,room⟩ := valid.mp (Option.isSome_iff_exists.mpr ⟨_,big⟩)
  obtain ⟨es,d,tr,seq,le⟩ := shadow nonneg (free_grow larger smallRun) nd room warm
  exact ((spec _ _ _ big).2.2.2.2 ⟨es,d,tr,seq,rfl⟩).trans le

end Cslib.Algorithms.Lean.WeightedPaging
