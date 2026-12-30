/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.List.MinMax

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

/-!
# Finite offline caching

The furthest-in-future manager from CLRS, fourth edition, section 15.4, pages 440-445.
The finite request list supplies each resident's first strict-future occurrence;
absence is the top element of `WithTop Nat`. Canonical `List.argmax` chooses the
first maximal resident, so ties are deterministic in the saved cache order.

Legal competitors may permute cache representations, but cannot prefetch, discard
on a hit, or evict while space remains. Misses are counted from actual emitted
events, not a separate counter. Zero capacity emits a miss for every real request.
Invalid initial lists are outside the semantic hypotheses, not normalized.

This scan implementation does not establish preprocessing or RAM/word/bit cost.
Retained Lean was authored by Codex at Adam Kiezun's explicit selection.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.OfflineCaching

universe u

/-- **Cache events.** A cache event over a type $\alpha$ of blocks records how one request is
served: either a hit on the requested block $r \in \alpha$, or a miss on the requested block $r$
together with an optional evicted block $v \in \alpha$, absent when nothing is evicted. -/
public inductive CacheEvent (α : Type u) where
  | hit (request : α)
  | miss (request : α) (evicted : Option α)
  deriving Repr, DecidableEq

/-- **Legal cache transitions.** For a type of blocks with decidable equality and a capacity
$k \in \mathbb{N}$, this is the labelled transition system whose states are lists of blocks (the
cache contents, in any order) and whose labels are cache events. Write $|C|$ for the length of a
list $C$, $x :: C$ for $C$ with $x$ prepended, and $C \setminus v$ for $C$ with the first occurrence
of $v$ removed. There is a transition from $C$ to $C'$ labelled by a hit on $r$ when $r \in C$ and
$C'$ is a permutation of $C$; labelled by a miss on $r$ with no eviction when $r \notin C$ and
either $k = 0$ and $C$ and $C'$ are both empty, or $|C| < k$ and $C'$ is a permutation of $r :: C$;
and labelled by a miss on $r$ evicting $v$ when $k > 0$, $r \notin C$, $|C| = k$, $v \in C$ and $C'$
is a permutation of $r :: (C \setminus v)$. -/
@[expose] public def cacheLTS {α : Type u} [DecidableEq α] (capacity : Nat) :
    Cslib.LTS (List α) (CacheEvent α) where
  Tr before event after := match event with
    | .hit request => request ∈ before ∧ after.Perm before
    | .miss request none => request ∉ before ∧
        ((capacity = 0 ∧ before = [] ∧ after = []) ∨
          (before.length < capacity ∧ after.Perm (request :: before)))
    | .miss request (some victim) =>
        0 < capacity ∧ request ∉ before ∧ before.length = capacity ∧
          victim ∈ before ∧ after.Perm (request :: before.erase victim)

@[no_expose] private def step {α : Type u} [DecidableEq α]
    (capacity : Nat) (request : α) (future cache : List α) : CacheEvent α × List α :=
  if request ∈ cache then (.hit request, cache)
  else if capacity = 0 then (.miss request none, [])
  else if cache.length < capacity then (.miss request none, request :: cache)
  else match List.argmax (β := WithTop Nat) (fun block => future.idxOf? block) cache with
    | some victim => (.miss request (some victim), request :: cache.erase victim)
    | none => (.miss request none, cache)

@[no_expose] private def run {α : Type u} [DecidableEq α] (capacity : Nat) :
    List α → List α → List (CacheEvent α) × List α
  | [], cache => ([], cache)
  | request :: future, cache =>
      let current := step capacity request future cache
      let suffix := run capacity future current.2
      (current.1 :: suffix.1, suffix.2)

/-- **Furthest-in-future caching.** Given a capacity $k$, a sequence of requested pages and an
initial cache (a list of pages), the furthest-in-future manager serves the requests in order
and returns the list of emitted cache events together with the final cache. A request for a
page $r$ already in the cache is a hit and leaves the cache unchanged. Otherwise it is a miss:
if $k = 0$, nothing is evicted and the cache becomes empty; if the cache holds fewer than $k$
pages, nothing is evicted and $r$ is added at the front; otherwise the manager evicts the cached
page whose next occurrence among the later requests is furthest away (a page never requested
again counts as infinitely far, and ties go to the page listed first in the cache), removes it
and adds $r$ at the front. -/
public def furthestInFuture {α : Type u} [DecidableEq α]
    (capacity : Nat) (requests initialCache : List α) : List (CacheEvent α) × List α :=
  run capacity requests initialCache

@[expose] public section

/-! ## Event API

Shared vocabulary for cache traces, used by online policies (`Online/Paging.lean`). -/

namespace CacheEvent

/-- **Page served by a cache event.** The page served by a cache event is the page it requests,
whether the event is a hit or a miss. -/
def request {α : Type u} : CacheEvent α → α
  | .hit r => r
  | .miss r _ => r

/-- **Miss indicator.** The miss indicator of a cache event is true if the event is a miss and
false if it is a hit. -/
def isMiss {α : Type u} : CacheEvent α → Bool
  | .hit _ => false
  | .miss _ _ => true

@[simp] theorem request_hit {α : Type u} (r : α) : (CacheEvent.hit r).request = r := rfl

@[simp] theorem request_miss {α : Type u} (r : α) (v : Option α) :
    (CacheEvent.miss r v).request = r := rfl

@[simp] theorem isMiss_hit {α : Type u} (r : α) : (CacheEvent.hit r).isMiss = false := rfl

@[simp] theorem isMiss_miss {α : Type u} (r : α) (v : Option α) :
    (CacheEvent.miss r v).isMiss = true := rfl

end CacheEvent

/-- **Number of misses in a trace.** The number of misses of a finite list of cache events is the
number of events in the list that are misses. -/
def misses {α : Type u} (events : List (CacheEvent α)) : Nat := events.countP CacheEvent.isMiss

private theorem misses_cons {α : Type u} (event : CacheEvent α) (events : List (CacheEvent α)) :
    misses (event :: events) = misses events + if event.isMiss then 1 else 0 :=
  List.countP_cons

/-! ## Legal traces and optimality -/

/-- **Legal cache transitions preserve valid caches.** Let the blocks have decidable equality, let
$k$ be a capacity and let $C \to C'$ be a legal cache transition for capacity $k$, labelled by any
cache event. If $C$ has no duplicate entries and length at most $k$, then $C'$ has no duplicate
entries and length at most $k$. -/
theorem cacheLTS_valid {α : Type u} [DecidableEq α] {capacity : Nat} {before after : List α}
    {event : CacheEvent α} (hstep : (cacheLTS capacity).Tr before event after)
    (hnodup : before.Nodup) (hcapacity : before.length ≤ capacity) :
    after.Nodup ∧ after.length ≤ capacity := by
  cases event with
  | hit request =>
      rcases hstep with ⟨_, hperm⟩
      exact ⟨hnodup.perm hperm.symm, hperm.length_eq ▸ hcapacity⟩
  | miss request victim =>
      cases victim with
      | none =>
          rcases hstep with ⟨hmiss, hzero | hspare⟩
          · rcases hzero with ⟨_, _, rfl⟩
            simp
          · rcases hspare with ⟨hspace, hperm⟩
            have hnew : (request :: before).Nodup := List.nodup_cons.mpr ⟨hmiss, hnodup⟩
            exact ⟨hnew.perm hperm.symm, by rw [hperm.length_eq]; simp; omega⟩
      | some victim =>
          rcases hstep with ⟨hpositive, hmiss, hfull, hvictim, hperm⟩
          have hnew : (request :: before.erase victim).Nodup :=
            List.nodup_cons.mpr ⟨fun h => hmiss (List.mem_of_mem_erase h), hnodup.erase victim⟩
          refine ⟨hnew.perm hperm.symm, ?_⟩
          rw [hperm.length_eq, List.length_cons, List.length_erase_of_mem hvictim]
          omega

/-- **Legal cache traces preserve valid caches.** Let $k$ be a capacity and suppose a finite
sequence of cache events leads from the cache $C$ to the cache $C'$ by legal cache transitions
for capacity $k$. If $C$ has no duplicate entries and length at most $k$, then $C'$ has no
duplicate entries and length at most $k$. -/
theorem cacheLTS_mtr_valid {α : Type u} [DecidableEq α] {capacity : Nat} {before after : List α}
    {events : List (CacheEvent α)} (h : (cacheLTS capacity).MTr before events after)
    (hnodup : before.Nodup) (hcapacity : before.length ≤ capacity) :
    after.Nodup ∧ after.length ≤ capacity :=
  Cslib.LTS.mtrInv_of_trInv (p := fun cache : List α => cache.Nodup ∧ cache.length ≤ capacity)
    (fun _ _ _ hstep hbefore => cacheLTS_valid hstep hbefore.1 hbefore.2)
    _ _ _ h ⟨hnodup, hcapacity⟩

private theorem step_legal {α : Type u} [DecidableEq α]
    (capacity : Nat) (request : α) (future cache : List α)
    (hcapacity : cache.length ≤ capacity) :
    (cacheLTS capacity).Tr cache (step capacity request future cache).1
      (step capacity request future cache).2 := by
  by_cases hhit : request ∈ cache
  · simp [step, hhit, cacheLTS]
  by_cases hzero : capacity = 0
  · have hempty : cache = [] := List.length_eq_zero_iff.mp (by omega)
    simp [step, hzero, hempty, cacheLTS]
  by_cases hspare : cache.length < capacity
  · simp [step, hhit, hzero, hspare, cacheLTS]
  have hfull : cache.length = capacity := by omega
  cases hvictim : List.argmax (β := WithTop Nat)
      (fun block => future.idxOf? block) cache with
  | none =>
      have hempty : cache = [] := List.argmax_eq_none.mp hvictim
      simp [hempty] at hfull
      exact False.elim (hzero hfull.symm)
  | some victim =>
      have hmem : victim ∈ cache := List.argmax_mem (β := WithTop Nat)
        (f := fun block => future.idxOf? block) (by rw [hvictim]; simp)
      simp [step, hhit, hzero, hvictim, cacheLTS, hfull, hmem, Nat.pos_of_ne_zero hzero]

private theorem step_request {α : Type u} [DecidableEq α]
    (capacity : Nat) (request : α) (future cache : List α) :
    (step capacity request future cache).1.request = request := by
  unfold step
  split_ifs
  · rfl
  · rfl
  · rfl
  · split <;> rfl

private theorem trace_perm {α : Type u} [DecidableEq α] {capacity : Nat}
    {before before' after : List α} {events : List (CacheEvent α)}
    (hbefore : before'.Perm before) (htrace : (cacheLTS capacity).MTr before events after) :
    ∃ after', (cacheLTS capacity).MTr before' events after' := by
  cases htrace with
  | refl => exact ⟨before', .refl⟩
  | @stepL _ event _ _ _ hstep hsuffix =>
      refine ⟨_, .stepL ?_ hsuffix⟩
      cases event with
      | hit request => exact ⟨hbefore.mem_iff.mpr hstep.1, hstep.2.trans hbefore.symm⟩
      | miss request victim =>
          cases victim with
          | none =>
              rcases hstep with ⟨hmiss, ⟨hcapacity, rfl, rfl⟩ | ⟨hspace, hperm⟩⟩
              · exact ⟨fun h => hmiss (hbefore.mem_iff.mp h), .inl ⟨hcapacity, hbefore.eq_nil, rfl⟩⟩
              · exact ⟨fun h => hmiss (hbefore.mem_iff.mp h), .inr
                  ⟨hbefore.length_eq ▸ hspace, hperm.trans (hbefore.symm.cons request)⟩⟩
          | some victim =>
              rcases hstep with ⟨hpositive, hmiss, hfull, hvictim, hperm⟩
              exact ⟨hpositive, fun h => hmiss (hbefore.mem_iff.mp h),
                hbefore.length_eq.trans hfull, hbefore.mem_iff.mpr hvictim,
                hperm.trans ((hbefore.symm.erase victim).cons request)⟩

@[no_expose] private def debt {α : Type u} [DecidableEq α]
    (requests : List α) (z y : α) : Nat :=
  @ite Nat (LT.lt (α := WithTop Nat) (requests.idxOf? z) (requests.idxOf? y))
    (LinearOrder.toDecidableLT (α := WithTop Nat) (requests.idxOf? z) (requests.idxOf? y)) 1 0

private theorem debt_le_one {α : Type u} [DecidableEq α]
    (requests : List α) (z y : α) : debt requests z y ≤ 1 := by
  unfold debt
  split <;> omega

private theorem debt_of_maximal {α : Type u} [DecidableEq α]
    (requests : List α) (z y : α)
    (hmax : LE.le (α := WithTop Nat) (requests.idxOf? y) (requests.idxOf? z)) :
    debt requests z y = 0 := by
  exact ite_eq_right (not_lt_of_ge (α := WithTop Nat) hmax)

private theorem debt_request_protected {α : Type u} [DecidableEq α]
    (future : List α) (z y : α) (hne : z ≠ y) : debt (z :: future) z y = 1 := by
  unfold debt
  rw [List.idxOf?_cons, List.idxOf?_cons]
  rw [ite_eq_left (show (z == z) = true from by simp),
    ite_eq_right (show ¬(z == y) = true from by simpa only [beq_iff_eq] using hne)]
  apply ite_eq_left
  cases hy : future.idxOf? y with
  | none =>
      change ((0 : Nat) : WithTop Nat) < ⊤
      exact WithTop.coe_lt_top _
  | some index =>
      change ((0 : Nat) : WithTop Nat) < (↑(index + 1) : WithTop Nat)
      exact WithTop.coe_lt_coe.mpr (Nat.zero_lt_succ _)

private theorem debt_request_other {α : Type u} [DecidableEq α]
    (future : List α) (request z y : α) (hz : request ≠ z) (hy : request ≠ y) :
    debt (request :: future) z y = debt future z y := by
  unfold debt
  rw [List.idxOf?_cons, List.idxOf?_cons]
  rw [ite_eq_right (show ¬(request == z) = true from by simpa only [beq_iff_eq] using hz),
    ite_eq_right (show ¬(request == y) = true from by simpa only [beq_iff_eq] using hy)]
  cases hzi : future.idxOf? z <;> cases hyi : future.idxOf? y
  · change (if (⊤ : WithTop Nat) < ⊤ then 1 else 0) =
      if (⊤ : WithTop Nat) < ⊤ then 1 else 0
    rfl
  · rename_i iy
    change (if (⊤ : WithTop Nat) < (↑(iy + 1) : WithTop Nat) then 1 else 0) =
      if (⊤ : WithTop Nat) < (↑iy : WithTop Nat) then 1 else 0
    simp
  · rename_i iz
    change (if (↑(iz + 1) : WithTop Nat) < ⊤ then 1 else 0) =
      if (↑iz : WithTop Nat) < ⊤ then 1 else 0
    simp
  · rename_i iz iy
    change (if (↑(iz + 1) : WithTop Nat) < (↑(iy + 1) : WithTop Nat) then 1 else 0) =
      if (↑iz : WithTop Nat) < (↑iy : WithTop Nat) then 1 else 0
    simp

private theorem common_update {α : Type u} [DecidableEq α]
    (common : List α) (request victim : α) (hnodup : common.Nodup)
    (hrequest : request ∉ common) (hvictim : victim ∈ common) :
    (request :: common.erase victim).Nodup ∧
      (request :: common.erase victim).length = common.length ∧
      victim ∉ request :: common.erase victim := by
  have hne : victim ≠ request := fun h => hrequest (h ▸ hvictim)
  refine ⟨List.nodup_cons.mpr
    ⟨fun h => hrequest (List.mem_of_mem_erase h), hnodup.erase victim⟩, ?_, ?_⟩
  · rw [List.length_cons, List.length_erase_of_mem hvictim]
    have hpositive : 0 < common.length := List.length_pos_of_mem hvictim
    omega
  · simp [hne, hnodup.not_mem_erase]

private theorem replace_common_perm {α : Type u} [DecidableEq α]
    (common : List α) (held request victim : α) (hne : held ≠ victim) :
    (held :: request :: common.erase victim).Perm
      (request :: (held :: common).erase victim) := by
  rw [List.erase_cons_tail (show ¬(held == victim) = true from
    fun h => hne (beq_iff_eq.mp h))]
  exact List.Perm.swap _ _ _

private theorem exchange_trace {α : Type u} [DecidableEq α]
    (capacity : Nat) (events : List (CacheEvent α)) (z y : α) (common final : List α)
    (hnodup : common.Nodup) (hz : z ∉ common) (hy : y ∉ common) (hne : z ≠ y)
    (hfull : (z :: common).length = capacity)
    (htrace : (cacheLTS capacity).MTr (z :: common) events final) :
    ∃ alternateEvents alternateFinal,
      (cacheLTS capacity).MTr (y :: common) alternateEvents alternateFinal ∧
      alternateEvents.map CacheEvent.request = events.map CacheEvent.request ∧
      misses alternateEvents ≤ misses events + debt (events.map CacheEvent.request) z y := by
  induction events generalizing z y common final with
  | nil => exact ⟨[], y :: common, .refl, rfl, Nat.zero_le _⟩
  | cons event events ih =>
      obtain ⟨after, hstep, hsuffix⟩ := Cslib.LTS.MTr.cons_iff.mp htrace
      have hpositive : 0 < capacity := by simpa only [List.length_cons] using
        (show 0 < common.length + 1 from Nat.zero_lt_succ _).trans_eq hfull
      cases event with
      | hit request =>
          rcases hstep with ⟨hrequest, hperm⟩
          by_cases hrequestz : request = z
          · subst request
            have halt : (cacheLTS capacity).Tr (y :: common) (.miss z (some y)) after :=
              ⟨hpositive, by simp [hne, hz], hfull, by simp,
                by simpa only [List.erase_cons_head] using hperm⟩
            refine ⟨.miss z (some y) :: events, final, .stepL halt hsuffix, rfl, ?_⟩
            simp [misses_cons, debt_request_protected _ z y hne]
          · have hrequestCommon : request ∈ common :=
              (List.mem_cons.mp hrequest).resolve_left hrequestz
            have hrequesty : request ≠ y := fun h => hy (h ▸ hrequestCommon)
            obtain ⟨normalizedFinal, hremaining⟩ := trace_perm hperm.symm hsuffix
            obtain ⟨alternateEvents, alternateFinal, halt, hmap, hcount⟩ :=
              ih z y common normalizedFinal hnodup hz hy hne hfull hremaining
            have hfirst : (cacheLTS capacity).Tr (y :: common) (.hit request) (y :: common) :=
              ⟨List.mem_cons_of_mem y hrequestCommon, List.Perm.refl _⟩
            refine ⟨.hit request :: alternateEvents, alternateFinal,
              .stepL hfirst halt, by simp [hmap], ?_⟩
            simpa [misses_cons, debt_request_other _ request z y hrequestz hrequesty] using hcount
      | miss request victim =>
          cases victim with
          | none =>
              rcases hstep with ⟨_, hzero | hspare⟩
              · omega
              · have := hspare.1
                omega
          | some victim =>
              rcases hstep with ⟨_, hmiss, _, hvictim, hperm⟩
              have hrequestz : request ≠ z := fun h => hmiss (by simp [h])
              have hrequestCommon : request ∉ common :=
                fun h => hmiss (List.mem_cons_of_mem z h)
              by_cases hvictimz : victim = z
              · subst victim
                rw [List.erase_cons_head] at hperm
                by_cases hrequesty : request = y
                · subst request
                  refine ⟨.hit y :: events, final, .stepL ⟨by simp, hperm⟩ hsuffix, rfl, ?_⟩
                  simp only [misses_cons, CacheEvent.isMiss_hit, CacheEvent.isMiss_miss,
                    Bool.false_eq_true, ↓reduceIte]
                  omega
                · have halt : (cacheLTS capacity).Tr (y :: common)
                      (.miss request (some y)) after :=
                    ⟨hpositive, by simp [hrequesty, hrequestCommon], hfull, by simp,
                      by simpa only [List.erase_cons_head] using hperm⟩
                  exact ⟨.miss request (some y) :: events, final,
                    .stepL halt hsuffix, rfl, Nat.le_add_right _ _⟩
              · have hvictimCommon : victim ∈ common :=
                  (List.mem_cons.mp hvictim).resolve_left hvictimz
                have hupdate := common_update common request victim
                  hnodup hrequestCommon hvictimCommon
                have hznew : z ∉ request :: common.erase victim := by
                  simp only [List.mem_cons, not_or]
                  exact ⟨Ne.symm hrequestz, fun h => hz (List.mem_of_mem_erase h)⟩
                have hnewfull : (z :: request :: common.erase victim).length = capacity := by
                  simpa only [List.length_cons, hupdate.2.1] using hfull
                have hnormalize : (z :: request :: common.erase victim).Perm after :=
                  (replace_common_perm common z request victim (Ne.symm hvictimz)).trans hperm.symm
                obtain ⟨normalizedFinal, hremaining⟩ := trace_perm hnormalize hsuffix
                by_cases hrequesty : request = y
                · subst request
                  obtain ⟨alternateEvents, alternateFinal, halt, hmap, hcount⟩ :=
                    ih z victim (y :: common.erase victim) normalizedFinal
                      hupdate.1 hznew hupdate.2.2 (Ne.symm hvictimz) hnewfull hremaining
                  have hfirst : (cacheLTS capacity).Tr (y :: common) (.hit y)
                      (victim :: y :: common.erase victim) :=
                    ⟨by simp, (List.Perm.swap y victim _).trans
                      ((List.perm_cons_erase hvictimCommon).symm.cons y)⟩
                  refine ⟨.hit y :: alternateEvents, alternateFinal,
                    .stepL hfirst halt, by simp [hmap], ?_⟩
                  have hbound := debt_le_one (events.map CacheEvent.request) z victim
                  simp only [misses_cons, CacheEvent.isMiss_hit, CacheEvent.isMiss_miss,
                    Bool.false_eq_true, ↓reduceIte]
                  omega
                · have hynew : y ∉ request :: common.erase victim := by
                    simp only [List.mem_cons, not_or]
                    exact ⟨Ne.symm hrequesty, fun h => hy (List.mem_of_mem_erase h)⟩
                  obtain ⟨alternateEvents, alternateFinal, halt, hmap, hcount⟩ :=
                    ih z y (request :: common.erase victim) normalizedFinal
                      hupdate.1 hznew hynew hne hnewfull hremaining
                  have hfirst : (cacheLTS capacity).Tr (y :: common)
                      (.miss request (some victim)) (y :: request :: common.erase victim) :=
                    ⟨hpositive, by simp [hrequesty, hrequestCommon], hfull,
                      List.mem_cons_of_mem y hvictimCommon,
                      replace_common_perm common y request victim
                        fun h => hy (h.symm ▸ hvictimCommon)⟩
                  refine ⟨.miss request (some victim) :: alternateEvents, alternateFinal,
                    .stepL hfirst halt, by simp [hmap], ?_⟩
                  simp only [misses_cons, CacheEvent.isMiss_miss, List.map_cons,
                    CacheEvent.request_miss, debt_request_other _ request z y hrequestz hrequesty]
                  omega

private theorem post_eviction {α : Type u} [DecidableEq α]
    (capacity : Nat) (cache : List α) (request z x : α)
    (hnodup : cache.Nodup) (hfull : cache.length = capacity)
    (hrequest : request ∉ cache) (hz : z ∈ cache) (hx : x ∈ cache) (hne : z ≠ x) :
    let common := request :: (cache.erase x).erase z
    common.Nodup ∧ z ∉ common ∧ x ∉ common ∧ (z :: common).length = capacity ∧
      (request :: cache.erase x).Perm (z :: common) ∧
      (request :: cache.erase z).Perm (x :: common) := by
  have hzErase : z ∈ cache.erase x := (hnodup.mem_erase_iff).mpr ⟨hne, hz⟩
  have hxErase : x ∈ cache.erase z := (hnodup.mem_erase_iff).mpr ⟨Ne.symm hne, hx⟩
  have hzRequest : z ≠ request := fun h => hrequest (h ▸ hz)
  have hxRequest : x ≠ request := fun h => hrequest (h ▸ hx)
  refine ⟨List.nodup_cons.mpr ⟨?_, (hnodup.erase x).erase z⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => hrequest (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  · simp [hzRequest, (hnodup.erase x).not_mem_erase]
  · simp only [List.mem_cons, not_or]
    exact ⟨hxRequest, fun h => hnodup.not_mem_erase (List.mem_of_mem_erase h)⟩
  · rw [List.length_cons, List.length_cons, List.length_erase_of_mem hzErase,
      List.length_erase_of_mem hx]
    have hpositive := List.length_pos_of_mem hzErase
    rw [List.length_erase_of_mem hx] at hpositive
    omega
  · exact (List.perm_cons_erase hzErase).cons request |>.trans (List.Perm.swap z request _)
  · rw [List.erase_comm x z]
    exact (List.perm_cons_erase hxErase).cons request |>.trans (List.Perm.swap x request _)

private theorem step_exchange {α : Type u} [DecidableEq α] {capacity : Nat}
    {future cache after final : List α} {event : CacheEvent α} {events : List (CacheEvent α)}
    (hnodup : cache.Nodup) (hstep : (cacheLTS capacity).Tr cache event after)
    (hsuffix : (cacheLTS capacity).MTr after events final)
    (hrequests : events.map CacheEvent.request = future) :
    ∃ alternateEvents alternateFinal,
      (cacheLTS capacity).MTr (step capacity event.request future cache).2
        alternateEvents alternateFinal ∧
      alternateEvents.map CacheEvent.request = future ∧
      misses ((step capacity event.request future cache).1 :: alternateEvents) ≤
        misses (event :: events) := by
  cases event with
  | hit request =>
      obtain ⟨normalizedFinal, hnormalized⟩ := trace_perm hstep.2.symm hsuffix
      exact ⟨events, normalizedFinal, by simpa [step, hstep.1] using hnormalized, hrequests,
        by simp [step, hstep.1]⟩
  | miss request victim =>
      cases victim with
      | none =>
          rcases hstep with ⟨hmiss, ⟨rfl, rfl, rfl⟩ | ⟨hspace, hperm⟩⟩
          · exact ⟨events, final, by simpa [step] using hsuffix, hrequests, by simp [step]⟩
          · obtain ⟨normalizedFinal, hnormalized⟩ := trace_perm hperm.symm hsuffix
            have hpositive : capacity ≠ 0 := Nat.ne_zero_of_lt hspace
            exact ⟨events, normalizedFinal,
              by simpa [step, hmiss, hspace, hpositive] using hnormalized, hrequests,
              by simp [step, hmiss, hspace, hpositive]⟩
      | some victim =>
          rcases hstep with ⟨hpositive, hmiss, hfull, hvictim, hperm⟩
          cases hselected : List.argmax (β := WithTop Nat)
              (fun block => future.idxOf? block) cache with
          | none => simp [List.argmax_eq_none.mp hselected] at hvictim
          | some selected =>
              have hcurrent : step capacity request future cache =
                  (.miss request (some selected), request :: cache.erase selected) := by
                simp [step, hmiss, hpositive.ne', hfull, hselected]
              simp only [CacheEvent.request_miss, hcurrent, misses_cons, CacheEvent.isMiss_miss,
                Nat.add_le_add_iff_right]
              by_cases heq : selected = victim
              · subst victim
                obtain ⟨normalizedFinal, hnormalized⟩ := trace_perm hperm.symm hsuffix
                exact ⟨events, normalizedFinal, hnormalized, hrequests, le_rfl⟩
              have hresident : selected ∈ cache := List.argmax_mem (β := WithTop Nat)
                (f := fun block => future.idxOf? block) (by rw [hselected]; simp)
              obtain ⟨hcommon, hzcommon, hxcommon, hcommonfull, hcompetitor, halternate⟩ :=
                post_eviction capacity cache request selected victim
                  hnodup hfull hmiss hresident hvictim heq
              obtain ⟨normalizedFinal, hnormalized⟩ :=
                trace_perm (hperm.trans hcompetitor).symm hsuffix
              obtain ⟨alternateEvents, alternateFinal, hexchanged, hmap, hcount⟩ :=
                exchange_trace capacity events selected victim _ normalizedFinal
                  hcommon hzcommon hxcommon heq hcommonfull hnormalized
              obtain ⟨savedFinal, hsaved⟩ := trace_perm halternate hexchanged
              have hzero := debt_of_maximal future selected victim
                (List.le_of_mem_argmax (β := WithTop Nat) (m := selected)
                  (f := fun block => future.idxOf? block) hvictim (by rw [hselected]; simp))
              exact ⟨alternateEvents, savedFinal, hsaved, hmap.trans hrequests,
                by simpa only [hrequests, hzero, Nat.add_zero] using hcount⟩

/-- **Furthest-in-future on no requests.** For every capacity $k$ and every list $C$ of blocks,
the furthest-in-future manager with capacity $k$ on the empty request list from the initial
cache $C$ emits no events and ends with the cache $C$, unchanged. -/
theorem furthestInFuture_nil {α : Type u} [DecidableEq α]
    (capacity : Nat) (initialCache : List α) :
    furthestInFuture capacity [] initialCache = ([], initialCache) := by
  rfl

/-- **One step of the furthest-in-future manager.** Write $x :: L$ for the list $L$ with $x$
prepended, $[\,]$ for the empty list, $|L|$ for the length of $L$, and $L \setminus v$ for $L$
with the first occurrence of $v$ removed. Write $\mathrm{FIF}_k(R, C) = (E, D)$ when the
furthest-in-future manager with capacity $k$ on the requests $R$ from the initial cache $C$ emits
the events $E$ and ends with the cache $D$. Write $\mathrm{hit}(r)$ for a hit on $r$,
$\mathrm{miss}(r)$ for a miss on $r$ with no eviction, and $\mathrm{miss}(r, v)$ for a miss on
$r$ evicting $v$. Let $C$ be a duplicate-free list of blocks with $|C| \le k$, let $r$ be a block
and $f$ a list of blocks, and for a block $b$ let $\nu(b) \in \mathbb{N} \cup \{\infty\}$ be the
position of the first occurrence of $b$ in $f$, or $\infty$ if $b$ does not occur in $f$.
If $r \in C$, then $\mathrm{FIF}_k(r :: f, C) = (\mathrm{hit}(r) :: E, D)$ where
$(E, D) = \mathrm{FIF}_k(f, C)$. If $k = 0$, then
$\mathrm{FIF}_k(r :: f, C) = (\mathrm{miss}(r) :: E, D)$ where $(E, D) = \mathrm{FIF}_k(f, [\,])$.
If $r \notin C$ and $|C| < k$, then $\mathrm{FIF}_k(r :: f, C) = (\mathrm{miss}(r) :: E, D)$
where $(E, D) = \mathrm{FIF}_k(f, r :: C)$. If $r \notin C$, $k > 0$ and $|C| = k$, and $v$ is
the first entry of $C$ at which $\nu$ is maximal on $C$, then
$\mathrm{FIF}_k(r :: f, C) = (\mathrm{miss}(r, v) :: E, D)$ where
$(E, D) = \mathrm{FIF}_k(f, r :: (C \setminus v))$. -/
theorem furthestInFuture_cons {α : Type u} [DecidableEq α]
    (capacity : Nat) (request : α) (future cache : List α)
    (hnodup : cache.Nodup) (hcapacity : cache.length ≤ capacity) :
    (request ∈ cache →
      furthestInFuture capacity (request :: future) cache =
        (.hit request :: (furthestInFuture capacity future cache).1,
          (furthestInFuture capacity future cache).2)) ∧
    (capacity = 0 →
      furthestInFuture capacity (request :: future) cache =
        (.miss request none :: (furthestInFuture capacity future []).1,
          (furthestInFuture capacity future []).2)) ∧
    (request ∉ cache → cache.length < capacity →
      furthestInFuture capacity (request :: future) cache =
        (.miss request none :: (furthestInFuture capacity future (request :: cache)).1,
          (furthestInFuture capacity future (request :: cache)).2)) ∧
    (request ∉ cache → 0 < capacity → cache.length = capacity →
      ∀ victim, List.argmax (β := WithTop Nat) (fun block => future.idxOf? block) cache =
          some victim →
        furthestInFuture capacity (request :: future) cache =
          (.miss request (some victim) ::
            (furthestInFuture capacity future (request :: cache.erase victim)).1,
            (furthestInFuture capacity future (request :: cache.erase victim)).2)) := by
  have hvalid : cache.Nodup ∧ cache.length ≤ capacity := ⟨hnodup, hcapacity⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hhit
    simp only [furthestInFuture, run, step, ite_eq_left hhit]
  · intro hzero
    have hempty : cache = [] :=
      List.length_eq_zero_iff.mp (Nat.le_zero.mp (hzero ▸ hvalid.2))
    simp [furthestInFuture, run, step, hzero, hempty]
  · intro hmiss hspare
    have hpositive : capacity ≠ 0 := by omega
    simp only [furthestInFuture, run, step, ite_eq_right hmiss,
      ite_eq_right hpositive, ite_eq_left hspare]
  · intro hmiss hpositive hfull victim hvictim
    have hnonzero : capacity ≠ 0 := by omega
    have hspare : ¬cache.length < capacity := by omega
    simp only [furthestInFuture, run, step, ite_eq_right hmiss,
      ite_eq_right hnonzero, ite_eq_right hspare, hvictim]

/-- **The furthest-in-future manager produces legal traces.** Let $k$ be a capacity, $R$ a list
of requested blocks and $C$ a duplicate-free list of blocks of length at most $k$. Let $E$ be the
events and $D$ the final cache produced by the furthest-in-future manager with capacity $k$ on
$R$ from the initial cache $C$. Then $E$ leads from $C$ to $D$ by legal cache transitions for
capacity $k$, the blocks requested by the events of $E$ are, in order, exactly $R$, and $D$ is
duplicate-free of length at most $k$. -/
theorem furthestInFuture_legal {α : Type u} [DecidableEq α]
    (capacity : Nat) (requests initialCache : List α)
    (hnodup : initialCache.Nodup) (hcapacity : initialCache.length ≤ capacity) :
    let output := furthestInFuture capacity requests initialCache
    (cacheLTS capacity).MTr initialCache output.1 output.2 ∧
      output.1.map (fun event => match event with
        | .hit request => request | .miss request _ => request) = requests ∧
      output.2.Nodup ∧ output.2.length ≤ capacity := by
  suffices h : (cacheLTS capacity).MTr initialCache (run capacity requests initialCache).1
      (run capacity requests initialCache).2 ∧
      (run capacity requests initialCache).1.map CacheEvent.request = requests from
    ⟨h.1, h.2, cacheLTS_mtr_valid h.1 hnodup hcapacity⟩
  induction requests generalizing initialCache with
  | nil => exact ⟨.refl, rfl⟩
  | cons request future ih =>
      have hstep := step_legal capacity request future initialCache hcapacity
      have hvalid := cacheLTS_valid hstep hnodup hcapacity
      have hsuffix := ih _ hvalid.1 hvalid.2
      exact ⟨.stepL hstep hsuffix.1, by simp only [run, List.map_cons, step_request, hsuffix.2]⟩

/-- **Furthest-in-future caching with zero capacity.** Run with capacity $0$ on a request
sequence $r_1, \dots, r_n$ from the empty cache, the furthest-in-future manager emits exactly
the events $\mathrm{miss}(r_1), \dots, \mathrm{miss}(r_n)$, one miss per request in order and
each evicting no page, and its final cache is empty. -/
theorem furthestInFuture_zero_capacity {α : Type u} [DecidableEq α] (requests : List α) :
    furthestInFuture 0 requests [] =
      (requests.map (fun request => CacheEvent.miss request none), []) := by
  induction requests with
  | nil => rfl
  | cons request future ih => simp_all [furthestInFuture, run, step]

/-- **Furthest-in-future caching has the fewest misses.** Let $k$ be a capacity, $R$ a list of
requested blocks and $C$ a duplicate-free list of blocks of length at most $k$. Let $E'$ be any
list of cache events that leads from $C$ to some final cache by legal cache transitions for
capacity $k$ and whose events serve, in order, exactly the blocks of $R$. Then the number of
misses among the events emitted by the furthest-in-future manager with capacity $k$ on $R$ from
the initial cache $C$ is at most the number of misses of $E'$. -/
theorem furthestInFuture_misses_le {α : Type u} [DecidableEq α]
    (capacity : Nat) (requests initialCache : List α)
    (hnodup : initialCache.Nodup) (hcapacity : initialCache.length ≤ capacity)
    (events : List (CacheEvent α)) (finalCache : List α)
    (hlegal : (cacheLTS capacity).MTr initialCache events finalCache)
    (hrequests : events.map CacheEvent.request = requests) :
    misses (furthestInFuture capacity requests initialCache).1 ≤ misses events := by
  induction requests generalizing initialCache events finalCache with
  | nil => exact Nat.zero_le _
  | cons request future ih =>
      cases events with
      | nil => simp at hrequests
      | cons event events =>
          obtain ⟨rfl, htail⟩ := List.cons.inj hrequests
          obtain ⟨after, hstep, hsuffix⟩ := Cslib.LTS.MTr.cons_iff.mp hlegal
          have hvalid := cacheLTS_valid
            (step_legal capacity event.request future initialCache hcapacity) hnodup hcapacity
          obtain ⟨alternateEvents, alternateFinal, halternate, hmap, hcount⟩ :=
            step_exchange hnodup hstep hsuffix htail
          have hbound := ih _ hvalid.1 hvalid.2 alternateEvents alternateFinal halternate hmap
          simp only [furthestInFuture, run, misses_cons] at hbound hcount ⊢
          omega

/-- **Optimality of furthest-in-future caching.** Let $k$ be a capacity, $R$ a list of requested
blocks and $C$ a duplicate-free list of blocks of length at most $k$. Let $E'$ be any list of
cache events that leads from $C$ to some final cache by legal cache transitions for capacity $k$
and whose events request, in order, exactly the blocks of $R$. Then the furthest-in-future
manager with capacity $k$ on $R$ from the initial cache $C$ emits at most as many miss events as
$E'$ contains.

Legal transitions may reorder the list representing the cache, so a competing trace need not
keep the manager's order. -/
theorem furthestInFuture_min_misses {α : Type u} [DecidableEq α]
    (capacity : Nat) (requests initialCache : List α)
    (hnodup : initialCache.Nodup) (hcapacity : initialCache.length ≤ capacity)
    (events : List (CacheEvent α)) (finalCache : List α)
    (hlegal : (cacheLTS capacity).MTr initialCache events finalCache)
    (hrequests : events.map (fun event => match event with
      | .hit request => request | .miss request _ => request) = requests) :
    (furthestInFuture capacity requests initialCache).1.countP
      (fun event => match event with | .hit _ => false | .miss _ _ => true) ≤
      events.countP (fun event => match event with | .hit _ => false | .miss _ _ => true) :=
  furthestInFuture_misses_le capacity requests initialCache hnodup hcapacity events finalCache
    hlegal hrequests

/-- **A legal step caches the served page.** Let $k > 0$ be a capacity. If a legal transition for
capacity $k$ takes a cache $C$ to a cache $C'$ by a cache event, then the page served by that
event lies in $C'$. -/
theorem request_mem_of_tr {α : Type u} [DecidableEq α] {capacity : Nat} (hpos : 0 < capacity)
    {before after : List α} {event : CacheEvent α}
    (h : (cacheLTS capacity).Tr before event after) : event.request ∈ after := by
  cases event with
  | hit r =>
      obtain ⟨hr, hperm⟩ := h
      exact hperm.mem_iff.2 hr
  | miss r v =>
      cases v with
      | none =>
          obtain ⟨_, (⟨h0, _, _⟩ | ⟨_, hperm⟩)⟩ := h
          · omega
          · exact hperm.mem_iff.2 List.mem_cons_self
      | some v =>
          obtain ⟨_, _, _, _, hperm⟩ := h
          exact hperm.mem_iff.2 List.mem_cons_self

/-- **A legal trace without misses serves only cached pages.** Let $k$ be a capacity. If a legal
trace of cache events for capacity $k$ starts from a cache $C$ and contains no miss, then every
page served by an event of the trace lies in $C$. -/
theorem request_mem_of_misses_eq_zero {α : Type u} [DecidableEq α] {capacity : Nat}
    {before after : List α} {events : List (CacheEvent α)}
    (h : (cacheLTS capacity).MTr before events after) (h0 : misses events = 0) :
    ∀ event ∈ events, event.request ∈ before := by
  induction h with
  | refl => simp
  | @stepL s1 e s2 es s3 htr _ ih =>
      cases e with
      | miss r v => simp [misses_cons] at h0
      | hit r =>
          obtain ⟨hr, hperm⟩ := htr
          have hes : misses es = 0 := by simpa [misses_cons] using h0
          exact List.forall_mem_cons.2 ⟨hr, fun e' he' => hperm.mem_iff.1 (ih hes e' he')⟩

/-- **A legal trace misses at least once.** Let $k$ be a capacity and $C$ a cache listing at most
$k$ pages, and consider a legal trace of cache events for capacity $k$ that starts from $C$. Let
$p$ be a page in $C$. If at least $k + 1$ distinct pages are each equal to $p$ or served by some
event of the trace, then the trace contains at least one miss. -/
theorem one_le_misses {α : Type u} [DecidableEq α] {capacity : Nat} {before after : List α}
    {events : List (CacheEvent α)} (h : (cacheLTS capacity).MTr before events after)
    (hcapacity : before.length ≤ capacity) {p : α} (hp : p ∈ before) {distinct : List α}
    (hdistinct : distinct.Nodup) (hlength : capacity + 1 ≤ distinct.length)
    (hsub : ∀ x ∈ distinct, x = p ∨ x ∈ events.map CacheEvent.request) : 1 ≤ misses events := by
  by_contra h0
  have h0 : misses events = 0 := by omega
  have hmem := request_mem_of_misses_eq_zero h h0
  have hsubset : distinct ⊆ before := fun x hx => by
    rcases hsub x hx with rfl | hx
    · exact hp
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact hmem e he
  have := (hdistinct.subperm hsubset).length_le
  omega

/-- **Furthest-in-future serves exactly the requests.** Let $k$ be a capacity, $R$ a list of
requested blocks and $C$ a duplicate-free list of blocks of length at most $k$. Then the events
emitted by the furthest-in-future manager with capacity $k$ on $R$ from the initial cache $C$
serve, in order, exactly the blocks of $R$. -/
theorem furthestInFuture_requests {α : Type u} [DecidableEq α]
    (capacity : Nat) (requests initialCache : List α)
    (hnodup : initialCache.Nodup) (hcapacity : initialCache.length ≤ capacity) :
    (furthestInFuture capacity requests initialCache).1.map CacheEvent.request = requests :=
  (furthestInFuture_legal capacity requests initialCache hnodup hcapacity).2.1

end

end Cslib.Algorithms.Lean.OfflineCaching
