/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Foundations.Semantics.PetriNet.Unfolding
import Mathlib.Tactic.FinCases

/-!
# Tests for Petri nets, occurrence nets and unfoldings

* `loop`: one marked place and one transition that takes its token and puts it back. The net is
  safe and is not an occurrence net, since it has a cycle.
* `choice`: one marked place and two transitions that compete for its token. It is an occurrence
  net, its transitions are in conflict with each other, and neither is in conflict with itself.
* `join`: the transitions `0` and `1` compete for the token of the place `0`, and the transition
  `2` takes a token from the output place of each. The transition `2` is in conflict with itself,
  so the net is not an occurrence net.
-/

namespace Cslib.PetriNetTest

open PetriNet

private def loop : PetriNet Unit Unit where
  pre _ := {()}
  post _ := {()}
  initial := {()}
  pre_nonempty _ := Finset.singleton_nonempty _

private def choice : PetriNet Unit Bool where
  pre _ := {()}
  post _ := ∅
  initial := {()}
  pre_nonempty _ := Finset.singleton_nonempty _

private def join : PetriNet (Fin 3) (Fin 3) where
  pre t := if t = 2 then {1, 2} else {0}
  post t := if t = 0 then {1} else if t = 1 then {2} else ∅
  initial := {0}
  pre_nonempty t := by split <;> simp

-- Firing the transition of `loop` at the initial marking gives the initial marking back.
example : loop.toLTS.Tr loop.initialMarking () loop.initialMarking := by
  refine ⟨fun p _ => ?_, fun p => ?_⟩ <;> simp [initialMarking, input, output, loop]

example : loop.IsSafe := by
  intro M hM
  refine hM.induction (motive := fun M => ∀ p, M p ≤ 1) (fun p => ?_) fun M t M' h ih p => ?_
  · simp [initialMarking, loop]
  · have h1 := ih p
    have h2 := h.1 p (by simp [loop])
    rw [h.2 p]
    have hin : loop.input p t = 1 := by simp [input, loop]
    have hout : loop.output t p = 1 := by simp [output, loop]
    omega

example : ¬loop.IsOccurrenceNet := fun h =>
  h.acyclic (.inl ()) (.tail (b := .inr ()) (.single (by simp [Flow, loop])) (by simp [Flow, loop]))

-- The associated place/transition net has the arc weights of the net.
example : (loop.toMarkedPlaceTransitionNet ⟨.inl ()⟩).weight (.inl ()) (.inr ()) = 1 :=
  loop.isOrdinary_toMarkedPlaceTransitionNet _ _ _
    ((flow_iff_weight_pos _ (.inl ()) (.inr ())).1 (by simp [Flow, loop]))

private theorem causalLE_choice {t : Bool} {x : Unit ⊕ Bool}
    (h : choice.CausalLE (.inr t) x) : x = .inr t := by
  induction h with
  | refl => rfl
  | @tail y z _ hyz ih =>
    subst ih
    rcases z with p | s
    · simp [Flow, choice] at hyz
    · exact hyz.elim

example : choice.IsOccurrenceNet := by
  obtain ⟨h₁, h₂⟩ := acyclic_and_finite_causalPast_of_rank (N := choice)
    (fun p => Set.toFinite _) (fun x => x.elim (fun _ => 0) fun _ => 1) (by
      rintro (p | t) (q | s) h
      · exact h.elim
      · exact Nat.zero_lt_one
      · simp [Flow, choice] at h
      · exact h.elim)
  refine ⟨h₁, h₂, fun p t ht => by simp [placePre, choice] at ht, ?_, ?_⟩
  · rintro t ⟨t₁, t₂, hne, h₁, h₂, -⟩
    exact hne (Sum.inr_injective ((causalLE_choice h₁).symm.trans (causalLE_choice h₂)))
  · ext p
    simp [placePre, choice]

example : choice.InConflict (.inr true) (.inr false) :=
  ⟨true, false, by decide, .refl, .refl, (), by simp [choice], by simp [choice]⟩

example : ¬choice.Concurrent (.inr true) (.inr false) := fun h =>
  h.2.2 ⟨true, false, by decide, .refl, .refl, (), by simp [choice], by simp [choice]⟩

example : ¬join.IsOccurrenceNet := fun h =>
  h.not_inConflict_self 2 ⟨0, 1, by decide,
    .tail (b := .inl 1) (.single (by simp [Flow, join])) (by simp [Flow, join]),
    .tail (b := .inl 2) (.single (by simp [Flow, join])) (by simp [Flow, join]),
    0, by simp [join], by simp [join]⟩

-- Every net has an unfolding, and any two are isomorphic.
example : ∃ (P T : Type) (β : BranchingProcess join P T), β.IsUnfolding :=
  exists_isUnfolding join

example {P T P' T' : Type} (β : BranchingProcess join P T) (β' : BranchingProcess join P' T')
    (h : β.IsUnfolding) (h' : β'.IsUnfolding) : β.Isomorphic β' :=
  h.isomorphic h'

end Cslib.PetriNetTest
