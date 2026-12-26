/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MathlibExt.Order.FixedPoints.Finset
import Mathlib.Order.Iterate
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Irreversible threshold activation

A weight matrix represents a finite network, with zero weight on missing edges. We need no
bound on the total incoming weight. The seed is included at every step of the auxiliary map
`H`, so its least fixed point can be computed starting from the empty set.
-/

@[expose] public section

namespace ThresholdActivation

open Finset

variable {V R : Type*} [DecidableEq V]

/-- An asynchronous run of an irreversible update `F` starts from `seed`. Each step either
waits or adds one inactive vertex in `F` of the current set. Fairness means that a vertex
which belongs to every proposed update from time `t` onwards is active at some time `s ≥ t`.
A stopped run repeats its last state. -/
def IsFairSchedule (F : Finset V → Finset V) (seed : Finset V) (B : ℕ → Finset V) : Prop :=
  B 0 = seed ∧
  (∀ t, B (t + 1) = B t ∨ ∃ v ∈ F (B t), v ∉ B t ∧ B (t + 1) = insert v (B t)) ∧
  ∀ t v, (∀ s ≥ t, v ∈ F (B s)) → ∃ s ≥ t, v ∈ B s

variable [Fintype V] [AddCommMonoid R] [Preorder R] [DecidableLE R]

/-- One synchronous activation round retains `A` and adds each vertex `v` whose incoming
weight from `A` reaches its threshold `θ v`. The weight from `u` to `v` is `w u v`. -/
def step (w : V → V → R) (θ : V → R) (A : Finset V) : Finset V :=
  A ∪ univ.filter fun v => θ v ≤ ∑ u ∈ A, w u v

/-- **Monotonicity and termination of irreversible threshold processes.** On a finite network
with nonnegative weights, let `F` be the synchronous threshold step and `H A = seed ∪ F A`.
Both maps are monotone. Writing `n` for the vertex count, `L = H^[n] ∅` is fixed by `H`,
is contained in every pre-fixed point of `H`, and is the least fixed point of `F` containing
`seed`. The synchronous iterates from `seed` increase, stay inside `L` and equal `L` from
round `n` on. Every fair asynchronous schedule from `seed` also stabilizes at `L`.

The argument uses only addition and a preorder preserved by addition. The reference is for
background on cascades, not the full weighted statement.

Source: [D. Easley and J. Kleinberg, *Networks, Crowds, and Markets*
(§19.3) (not read; unverified)][easley2010networks]. -/
theorem termination [AddLeftMono R] (w : V → V → R) (θ : V → R)
    (hw : ∀ u v, 0 ≤ w u v) (seed : Finset V) :
    let F := step w θ
    let H := fun A => seed ∪ F A
    let L := lfpFin H
    Monotone F ∧ Monotone H ∧ H L = L ∧ (∀ A, H A ⊆ A → L ⊆ A) ∧
      IsLeast {A | seed ⊆ A ∧ F A = A} L ∧
      Monotone (fun t : ℕ => F^[t] seed) ∧ (∀ t : ℕ, F^[t] seed ⊆ L) ∧
      (∀ t ≥ Fintype.card V, F^[t] seed = L) ∧
      ∀ B, IsFairSchedule F seed B → ∃ t, ∀ s ≥ t, B s = L := by
  intro F H L
  have hF : Monotone F := by
    intro A B h
    refine union_subset_union h (monotone_filter_right _ ?_)
    intro v _ hv
    exact hv.trans (sum_mono_set_of_nonneg (fun u => hw u v) h)
  have hH : Monotone H := fun _ _ h => union_subset_union (Subset.refl _) (hF h)
  have hL : H L = L := lfpFin_fixed hH
  have hmin (A : Finset V) (h : H A ⊆ A) : L ⊆ A := lfpFin_le hH h
  have hseed : seed ⊆ L := subset_union_left.trans hL.le
  have hclosed : F L ⊆ L := subset_union_right.trans hL.le
  have hleast : IsLeast {A | seed ⊆ A ∧ F A = A} L :=
    ⟨⟨hseed, Subset.antisymm hclosed subset_union_left⟩,
      fun A h => hmin A (union_subset h.1 h.2.le)⟩
  have hchain : Monotone (fun t : ℕ => F^[t] seed) :=
    Monotone.monotone_iterate_of_le_map (f := F) (x := seed) hF subset_union_left
  have hbound (t : ℕ) : F^[t] seed ⊆ L := by
    induction t with
    | zero => exact hseed
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (hF ih).trans hclosed
  refine ⟨hF, hH, hL, hmin, hleast, hchain, hbound, ?_, ?_⟩
  · -- The seeded iteration from below cannot get ahead of the synchronous rounds.
    have hcatch (t : ℕ) : H^[t] ∅ ⊆ F^[t] seed := by
      induction t with
      | zero => exact empty_subset _
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact union_subset ((hchain (Nat.zero_le t)).trans subset_union_left) (hF ih)
    intro t ht
    exact Subset.antisymm (hbound t) ((hcatch _).trans (hchain ht))
  · rintro B ⟨hinit, hmove, hfair⟩
    have hmono : Monotone B := monotone_nat_of_le_succ fun t => by
      rcases hmove t with he | ⟨v, _, _, he⟩
      · exact he.ge
      · rw [he]; exact subset_insert _ _
    have hinside (t : ℕ) : B t ⊆ L := by
      induction t with
      | zero => rw [hinit]; exact hseed
      | succ t ih =>
        rcases hmove t with he | ⟨v, hv, _, he⟩
        · rw [he]; exact ih
        · rw [he]; exact insert_subset (hclosed (hF ih hv)) ih
    -- At a maximal visited set, no further growth is possible. Fairness makes it closed.
    obtain ⟨_, ⟨t, rfl⟩, hmax⟩ := (Set.range B).toFinite.exists_maximal (Set.range_nonempty B)
    have hstop (s : ℕ) (hs : t ≤ s) : B s ⊆ B t := hmax (Set.mem_range_self s) (hmono hs)
    have hpre : F (B t) ⊆ B t := by
      intro v hv
      obtain ⟨s, hs, hvs⟩ := hfair t v fun s hs => hF (hmono hs) hv
      exact hstop s hs hvs
    have hstart : seed ⊆ B t := hinit ▸ hmono (Nat.zero_le t)
    exact ⟨t, fun s hs => Subset.antisymm (hinside s)
      ((hmin _ (union_subset hstart hpre)).trans (hmono hs))⟩

end ThresholdActivation
