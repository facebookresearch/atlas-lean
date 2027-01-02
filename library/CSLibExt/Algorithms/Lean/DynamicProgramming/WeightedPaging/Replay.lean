/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging

/-!
# Replay and check the entire paging certificate

Choices in a trace specify both the request and the true victim, if any. Replaying the
certificate requires no optimization and no lookahead. Keep a canonical order in each
snapshot (fetched page first); arbitrary cache permutations in the original transition
system do not change the resident pages or the legality of any subsequent event.
-/

public section

namespace Cslib.Algorithms.Lean.WeightedPaging
open OfflineCaching
variable {α C : Type*} [DecidableEq α]

private def nextCache (k : ℕ) (c : List α) : CacheEvent α → List α
  | .hit _ => c
  | .miss p none => if k=0 then [] else p::c
  | .miss p (some v) => p::c.erase v

private theorem next_unique {k : ℕ} {c : List α} {p e d} (h : (e, d) ∈ choices k c p) :
    d = nextCache k c e := by
  unfold choices at h; split at h
  next => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h); rfl
  next =>
    split at h
    next zero => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h); simp [nextCache,zero]
    next pos =>
      split at h
      next => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h); simp [nextCache,pos]
      next => obtain ⟨_,_,eq⟩ := List.mem_map.mp h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm; rfl

/-- **Replay a sequence of hits and evictions without using the optimizer.** Return the
cache immediately after each request. For a duplicate-free initial cache within capacity,
an alleged hit on a nonresident, a miss on a resident, or an incorrect or missing eviction
is rejected at the step where it occurs.
The initial cache's well-formedness is a separate input check in `solve`.

Source: certificate checker here for the weighted paging model of Bansal et al.,
[§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
def replay (k : ℕ) (c : List α) : List (CacheEvent α) → Option (List (List α))
  | [] => some []
  | e::es =>
    let d := nextCache k c e
    if (e, d) ∈ choices k c e.request then (replay k d es).map (d::·) else none

/-- **Every snapshot passes the original single-step predicate.** Assume the initial cache
is duplicate-free and within capacity. The snapshots have
exactly the event length, and each successive pair of caches, starting at the supplied
cache, is linked by the corresponding original hit or miss event.

Source: replay correctness for Bansal et al.'s setting,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1), in terms of the existing transition system. -/
theorem replay_steps (k : ℕ) {c : List α} (nd : c.Nodup) (room : c.length ≤ k)
    {es hs} (ok : replay k c es = some hs) : hs.length = es.length ∧
      List.Forall₂ (fun e (pair : List α × List α) => (cacheLTS k).Tr pair.1 e pair.2)
        es ((c::hs).zip hs) := by
  induction es generalizing c hs with
  | nil => cases ok; exact ⟨rfl,.nil⟩
  | cons e es ih =>
    rw [replay] at ok; split at ok
    next yes =>
      obtain ⟨tail,ret,eq⟩ := Option.map_eq_some_iff.mp ok; subst hs
      have step := (choices_sound room yes).2
      obtain ⟨nd',room'⟩ := cacheLTS_mtr_valid (Cslib.LTS.MTr.single _ step) nd room
      obtain ⟨len,steps⟩ := ih nd' room' ret
      exact ⟨congrArg Nat.succ len,.cons step steps⟩
    next => contradiction

/-- **Every legal trace replays to the same final contents.** The original trace may
arbitrarily reorder caches between requests. Starting from any permutation still emits
one checked history whose last snapshot has precisely the original final residents.
For no requests the designated final state is the original starting cache.

Source: cache-state symmetry proved here for weighted paging in Bansal et al.,
[§1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem replay_complete {k : ℕ} {b d : List α} {es} (legal : (cacheLTS k).MTr b es d)
    {c : List α} (perm : c.Perm b) : ∃ hs, replay k c es = some hs ∧ (hs.getLastD c).Perm d := by
  induction legal generalizing c with
  | refl => exact ⟨[],rfl,perm⟩
  | @stepL b e f es d step _ ih =>
    obtain ⟨t,yes,final⟩ := choices_complete perm step; obtain rfl := next_unique yes
    obtain ⟨hs,ok,last⟩ := ih final
    exact ⟨nextCache k c e :: hs,by simp [replay,yes,ok],by cases hs <;> exact last⟩

/-- **Replay the attaining result, including all intermediate caches.** This links the
solver's chronological certificate, its final residents and every single-step transition.

Source: original trace certification here for the demand-paging model of Bansal et al.,
[§1, p. 1](https://arxiv.org/pdf/2011.09076v2#page=1). -/
theorem solve_replay [AddCommMonoid C] [LinearOrder C] [IsOrderedAddMonoid C]
    {k : ℕ} {w : α → C} {c xs : List α} {v es d} (ret : solve k w c xs = some (v, es, d)) :
    ∃ hs, replay k c es = some hs ∧ hs.length = xs.length ∧ (hs.getLastD c).Perm d ∧
      List.Forall₂ (fun e (pair : List α × List α) => (cacheLTS k).Tr pair.1 e pair.2)
        es ((c::hs).zip hs) := by
  obtain ⟨valid,spec⟩ := solve_spec k w c xs
  obtain ⟨nd,room⟩ := valid.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)
  obtain ⟨legal,requests,_⟩ := spec _ _ _ ret
  obtain ⟨hs,run,last⟩ := replay_complete legal (List.Perm.refl c)
  obtain ⟨len,each⟩ := replay_steps k nd room run
  exact ⟨hs,run,by simpa [← requests] using len,last,each⟩

end Cslib.Algorithms.Lean.WeightedPaging
