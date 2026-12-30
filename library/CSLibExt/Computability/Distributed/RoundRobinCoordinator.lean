/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Nat

/-!
# Round-robin coordinators

In the rotating-coordinator paradigm, the processes are listed in a fixed order $L$ without
repetitions, of length $n \ge 1$, and round $r$ is coordinated by the process at position
$r \bmod n$ of $L$. This module proves the two facts about this schedule that consensus
protocols use: every process coordinates some round of every window of $n$ consecutive rounds,
and if at most $t < n$ processes are faulty, every window of $t + 1$ consecutive rounds has a
round with a correct coordinator.

## Main results

* `Cslib.Distributed.RoundRobin.coordinators_reach_every_process_and_avoid_faulty`: both facts.

## Implementation notes

* Positions in $L$ are counted from $0$, so the coordinator of round $r$ is `L[r % L.length]`.
* Both facts come from Mathlib's lemmas on the residues of $n$ consecutive numbers
  $s, \ldots, s + n - 1$: `Nat.image_Ico_mod` (they are all of $0, \ldots, n - 1$) gives the
  first, and `Nat.mod_injOn_Ico` (they are pairwise distinct) gives the second, since the
  $t + 1$ coordinators of a window are then distinct and cannot all lie in a set of at most $t$
  faulty processes.
* The faulty processes form an arbitrary `Finset` of at most $t$ elements of the type of
  processes; it need not be contained in $L$.
-/

@[expose] public section

namespace Cslib.Distributed.RoundRobin

/-- **Round-robin coordinators reach every process and avoid faulty ones.** Let $L$ be a list of
$n \ge 1$ processes without repetitions, with positions $0, 1, \ldots, n - 1$, and let the
coordinator of round $r \in \mathbb{N}$ be the process $L[r \bmod n]$ at position $r \bmod n$.
Then, for every $s \in \mathbb{N}$, every process of $L$ is the coordinator of some round $r$
with $s \le r < s + n$. Moreover, let $t < n$ be a natural number and let $F$ be a finite set of
at most $t$ processes, the faulty ones. Then, for every $s \in \mathbb{N}$, some round $r$ with
$s \le r < s + t + 1$ has a coordinator that is not in $F$.

Sources:
- Both window bounds are derived here for the zero-based list schedule.
- For a cyclic assignment of phases rather than individual rounds, see
  [C. Dwork, N. Lynch and L. Stockmeyer, *Consensus in the Presence of Partial Synchrony*,
  Journal of the ACM 35(2), 1988 (§3.2.1, Algorithm 1, p. 296)][dwork1988consensus].
- For rotating coordinators, see [T. D. Chandra and S. Toueg, *Unreliable Failure Detectors for
  Reliable Distributed Systems*, Journal of the ACM 43(2), 1996
  (§6.2, Figure 6)][chandra1996unreliable] (not read; unverified). -/
theorem coordinators_reach_every_process_and_avoid_faulty {P : Type*} (L : List P)
    (hL : L.Nodup) (hn : 0 < L.length) :
    (∀ p ∈ L, ∀ s : ℕ, ∃ r, s ≤ r ∧ r < s + L.length ∧
      L[r % L.length]'(Nat.mod_lt r hn) = p) ∧
    ∀ (t : ℕ) (F : Finset P), t < L.length → F.card ≤ t →
      ∀ s : ℕ, ∃ r, s ≤ r ∧ r < s + (t + 1) ∧ L[r % L.length]'(Nat.mod_lt r hn) ∉ F := by
  refine ⟨fun p hp s => ?_, fun t F ht hF s => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hmem : i ∈ (Finset.Ico s (s + L.length)).image (· % L.length) := by
      rw [Nat.image_Ico_mod]
      exact Finset.mem_range.2 hi
    obtain ⟨r, hr, hri⟩ := Finset.mem_image.1 hmem
    rw [Finset.mem_Ico] at hr
    exact ⟨r, hr.1, hr.2, by simp only [hri]⟩
  · classical
    let g : ℕ → P := fun r => L[r % L.length]'(Nat.mod_lt _ hn)
    have hsub : (Finset.Ico s (s + (t + 1)) : Set ℕ) ⊆ Finset.Ico s (s + L.length) := by
      intro x hx
      simp only [Finset.coe_Ico, Set.mem_Ico] at hx ⊢
      omega
    have hinj : Set.InjOn g (Finset.Ico s (s + (t + 1))) := fun a ha b hb hab =>
      Nat.mod_injOn_Ico s L.length (hsub ha) (hsub hb) ((hL.getElem_inj_iff).1 hab)
    have hcard : ((Finset.Ico s (s + (t + 1))).image g).card = t + 1 := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
      omega
    have hnot : ¬ (Finset.Ico s (s + (t + 1))).image g ⊆ F := fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨x, hx, hxF⟩ := Finset.not_subset.1 hnot
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_Ico] at hr
    exact ⟨r, hr.1, hr.2, hxF⟩

end Cslib.Distributed.RoundRobin
