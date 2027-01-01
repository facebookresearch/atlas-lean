/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CoalitionalStability
import MathlibExt.GameTheory.Matching.StableMechanism

/-! # Tests for coalitional stability in a firm-worker market -/

namespace MathlibExtTest.GameTheory.Matching.CoalitionalStability

open MathlibExt.GameTheory.Matching
open CollegeAdmissions
open StableMechanism (rankOrder)

section

variable {F W : Type*} [Finite F] [Fintype W] [DecidableEq W]
  (M : FirmWorkerMarket F W) (m : Assignment W F M.quota) (f : F)

-- Incumbents need not strictly prefer their own firm to itself.
example : M.IsFeasibleDeviation m f (roster m.assign f) ∧
    ¬ M.IsProfitableDeviation m f (roster m.assign f) := by
  refine ⟨⟨m.capacity f, ?_⟩, lt_irrefl _⟩
  simp

-- Dismissing everyone is feasible even when the workers would rather stay.
example (h : M.IsStable m) : M.utility f ∅ ≤ M.payoff m f := by
  apply le_of_not_gt
  exact fun h' => h.2 f ∅ ⟨by simp [FirmWorkerMarket.IsFeasibleDeviation], h'⟩

example {s : Finset W} (hs : M.quota f < s.card) : ¬ M.IsFeasibleDeviation m f s :=
  fun h => hs.not_ge h.1

-- A newcomer who prefers their current position can refuse the offer.
example {w : W} {s : Finset W} (hw : w ∈ s)
    (hp : (M.workerPrefs w).lt (m.assign w) (some f)) : ¬ M.IsFeasibleDeviation m f s := by
  intro h
  have hne : m.assign w ≠ some f := by
    intro he
    rw [he] at hp
    exact (M.workerPrefs w).irrefl _ hp
  have hnew := h.2 w (Finset.mem_sdiff.mpr ⟨hw, fun hmem => hne (mem_roster.mp hmem)⟩)
  exact (M.workerPrefs w).irrefl _ ((M.workerPrefs w).trans hp hnew)

example {w : W} (hw : (M.workerPrefs w).lt none (m.assign w)) : ¬ M.IsStable m :=
  fun h => h.1 w hw

end

-- One worker and one firm, each preferring employment. The only stable assignment hires the
-- worker: from unemployment the singleton roster gives a feasible and profitable deviation.
example : ∃ M : FirmWorkerMarket Unit Unit, ∀ m : Assignment Unit Unit M.quota,
    M.IsStable m ↔ m.assign () = some () := by
  let M : FirmWorkerMarket Unit Unit := {
    quota := fun _ => 1
    quota_pos := fun _ => Nat.zero_lt_one
    workerPrefs := fun _ => rankOrder (fun x => x.elim 1 (fun _ => 0)) (by
      intro x y; cases x <;> cases y <;> simp)
    utility := fun _ s => if () ∈ s then 1 else 0
    utility_injective := by
      intro f s t h
      ext w
      cases w
      by_cases hs : () ∈ s <;> by_cases ht : () ∈ t <;> simp_all
    swap_iff := by intros; simp
    add_iff := by
      intro f s w hw
      cases w
      simp [hw] }
  refine ⟨M, fun m => ?_⟩
  constructor
  · intro h
    by_contra hn
    apply h.2 () {()}
    constructor
    · refine ⟨by simp [M], ?_⟩
      intro w _
      cases w
      have he : m.assign () = none := by cases ha : m.assign () <;> simp_all
      rw [he]
      exact Nat.zero_lt_one
    · simp [FirmWorkerMarket.IsProfitableDeviation, FirmWorkerMarket.payoff, M, hn]
  · intro ha
    constructor
    · intro w
      cases w
      rw [ha]
      exact Nat.not_lt_zero 1
    · rintro f s ⟨_, hp⟩
      cases f
      apply not_le_of_gt hp
      by_cases hs : () ∈ s <;> simp [FirmWorkerMarket.payoff, M, ha, hs]

end MathlibExtTest.GameTheory.Matching.CoalitionalStability
