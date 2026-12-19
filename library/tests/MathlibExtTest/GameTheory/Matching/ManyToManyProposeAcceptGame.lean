/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ManyToManyProposeAcceptGame
import Mathlib.Tactic

/-!
# Tests for the propose-and-accept game

One worker and one firm, each preferring the other to no partner:

* the profile in which the firm proposes the worker and the worker always proposes the firm is a
  subgame-perfect Nash equilibrium, whose outcome matches the two;
* the profile in which the worker never proposes is not one: the worker would rather accept;
* the profile in which the firm proposes nobody and the worker always proposes meets the workers'
  condition, but not the firm's: the firm would rather propose the worker.
-/

open Finset MathlibExt.Order MathlibExt.GameTheory.ManyToManyMatching

namespace MathlibExtTest.GameTheory.ManyToManyProposeAcceptGame

-- Two sets of partners of one agent with the same number of members are equal.
theorem eq_of_card_eq : ∀ A B : Finset Unit, A.card = B.card → A = B := by decide

-- The preference for a partner over none, on the sets of partners of one agent.
def pref : StrictTotalOrder (Finset Unit) :=
  StrictTotalOrder.mk (fun A B => B.card < A.card) (fun A => lt_irrefl A.card)
    (fun h₁ h₂ => lt_trans h₂ h₁) (fun {A B} h => by
      rcases lt_trichotomy A.card B.card with h1 | h1 | h1
      · exact Or.inr h1
      · exact absurd (eq_of_card_eq A B h1) h
      · exact Or.inl h1)

-- The market of one worker and one firm with that preference.
def market : Market Unit Unit := ⟨fun _ => pref, fun _ => pref⟩

-- A set of partners is weakly preferred to each of its subsets.
theorem weakly_preferred_of_subset : ∀ S A : Finset Unit, A ⊆ S → S = A ∨ A.card < S.card := by
  decide

-- The firm proposes the worker.
def η : Unit → Finset Unit := fun _ => {()}

-- The worker proposes the firm at every profile of the firms' proposals.
def ξ : Unit → (Unit → Finset Unit) → Finset Unit := fun _ _ => {()}

-- The worker proposes no firm.
def ξ₀ : Unit → (Unit → Finset Unit) → Finset Unit := fun _ _ => ∅

-- The outcome matches the worker with the firm.
example : (proposeAcceptOutcome η ξ).workers () = {()} ∧
    (proposeAcceptOutcome η ξ).firms () = {()} := by
  decide

-- The worker's strategy `ξ` meets the workers' condition at every profile.
theorem worker_condition : ∀ (ν : Unit → Finset Unit) (w : Unit) (A : Finset Unit),
    (∀ f ∈ A, w ∈ ν f) → (proposeAcceptOutcome ν ξ).firms w = A ∨
      (market.prefW w).lt ((proposeAcceptOutcome ν ξ).firms w) A :=
  fun _ _ A hA => weakly_preferred_of_subset _ A fun f hf =>
    mem_filter.mpr ⟨mem_singleton.mpr rfl, hA f hf⟩

theorem isProposeAcceptEquilibrium : market.IsProposeAcceptEquilibrium η ξ := by
  refine ⟨worker_condition, fun f A => ?_⟩
  have h₁ : (proposeAcceptOutcome η ξ).workers f = {()} := by
    cases f
    decide
  have h₂ : (proposeAcceptOutcome (Function.update η f A) ξ).workers f = A := by
    ext x
    simp [proposeAcceptOutcome, ξ]
  rw [h₁, h₂]
  exact weakly_preferred_of_subset {()} A fun x _ => mem_singleton.mpr rfl

-- The worker would rather accept the firm's proposal than reject it.
example : ¬ market.IsProposeAcceptEquilibrium η ξ₀ := by
  intro h
  have hA : ∀ f ∈ ({()} : Finset Unit), () ∈ η f := fun f _ => mem_singleton.mpr rfl
  have hfirms : (proposeAcceptOutcome η ξ₀).firms () = ∅ := by decide
  rcases h.1 η () {()} hA with h' | h'
  · rw [hfirms] at h'
    exact absurd h' (by decide)
  · rw [hfirms] at h'
    exact absurd h' (by decide : ¬ (({()} : Finset Unit).card < (∅ : Finset Unit).card))

-- The firm proposes nobody.
def η₀ : Unit → Finset Unit := fun _ => ∅

-- The firm would rather propose the worker, who accepts, than propose nobody.
example : ¬ market.IsProposeAcceptEquilibrium η₀ ξ := by
  intro h
  have h₁ : (proposeAcceptOutcome η₀ ξ).workers () = ∅ := by decide
  have h₂ : (proposeAcceptOutcome (Function.update η₀ () {()}) ξ).workers () = {()} := by
    ext x
    simp [proposeAcceptOutcome, ξ]
  rcases h.2 () {()} with h' | h'
  · rw [h₁, h₂] at h'
    exact absurd h' (by decide)
  · rw [h₁, h₂] at h'
    exact absurd h' (by decide : ¬ (({()} : Finset Unit).card < (∅ : Finset Unit).card))

end MathlibExtTest.GameTheory.ManyToManyProposeAcceptGame
