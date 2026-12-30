/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralSeriesByCommutators

/-!
# Tests for the commutator test of central series

The descending chain `⊤ ≥ ⊥ ≥ ⊥ ≥ ⋯` is central exactly when the group is commutative, which
exercises both directions of the descending test; the constant chain `⊥` exercises the ascending
test, including the normality of its terms.
-/

public section

open Subgroup

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The chain `⊤, ⊥, ⊥, …`. -/
def topThenBot (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | _ + 1 => ⊥

theorem topThenBot_antitone : Antitone (topThenBot G) := by
  intro a b hab
  cases b with
  | zero => cases a with
    | zero => exact le_rfl
    | succ a => exact absurd hab (by omega)
  | succ b => exact bot_le

/-- If the descending chain `⊤, ⊥, ⊥, …` is central, every two elements commute. -/
example (h : ∀ k, ∃ _ : (topThenBot G (k + 1)).Normal,
      (topThenBot G k).map (QuotientGroup.mk' (topThenBot G (k + 1))) ≤
        center (G ⧸ topThenBot G (k + 1)))
    (a b : G) : a * b = b * a := by
  have hc := (descending_chain_isCentral_iff _ rfl topThenBot_antitone).mp h 0
  have h1 : ⁅a, b⁆ ∈ (⊥ : Subgroup G) :=
    commutator_le.mp hc a (mem_top a) b (mem_top b)
  exact commutatorElement_eq_one_iff_mul_comm.mp (mem_bot.mp h1)

/-- In a commutative group the descending chain `⊤, ⊥, ⊥, …` is central. -/
example {A : Type*} [CommGroup A] : ∀ k, ∃ _ : (topThenBot A (k + 1)).Normal,
    (topThenBot A k).map (QuotientGroup.mk' (topThenBot A (k + 1))) ≤
      center (A ⧸ topThenBot A (k + 1)) := by
  refine (descending_chain_isCentral_iff _ rfl topThenBot_antitone).mpr fun k => ?_
  refine commutator_le.mpr fun g _ h _ => ?_
  change ⁅g, h⁆ ∈ (⊥ : Subgroup A)
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm g h

/-- The constant chain `⊥, ⊥, …` is an ascending central chain. -/
example : ∀ k, ∃ _ : ((fun _ : ℕ => (⊥ : Subgroup G)) k).Normal,
    ((fun _ : ℕ => (⊥ : Subgroup G)) (k + 1)).map
      (QuotientGroup.mk' ((fun _ : ℕ => (⊥ : Subgroup G)) k)) ≤
      center (G ⧸ (fun _ : ℕ => (⊥ : Subgroup G)) k) :=
  (ascending_chain_isCentral_iff _ rfl monotone_const).mpr fun _ => by simp
