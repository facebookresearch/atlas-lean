/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Foundations.Semantics.PlaceTransitionNet.FairFiring
import Mathlib.Data.Fintype.Fin

/-!
# Tests for fair firing sequences of Petri nets

Two self-loops of weight two share the two tokens of one place. Firing only one of them is not
fair, although it is fair with respect to a family that asks for some transition of the pair, and
alternating them is fair. In a second net a transition that removes the only token stays enabled
until it ends every run, so the net has infinite firing sequences but none of them is fair. Nets
without transitions, or whose only transition fires once, have no infinite firing sequence.
-/

namespace Cslib.PlaceTransitionNetFairFiringTest

open PlaceTransitionNet MarkedPlaceTransitionNet

-- Two transitions that take two tokens from the single place and put them back.
private def loops : MarkedPlaceTransitionNet Unit Bool where
  nonempty := ⟨.inl ()⟩
  input _ _ := 2
  output _ _ := 2
  initial _ := 2

private theorem loops_enabled (t : Bool) : loops.Enabled loops.initial t := fun _ => le_rfl

-- Every sequence of transitions fires along the constant sequence of markings.
private theorem loops_firing (σ : ωSequence Bool) :
    loops.IsInfiniteFiringSequence (ωSequence.const loops.initial) σ :=
  ⟨rfl, fun n => ⟨loops_enabled (σ n), fun _ => rfl⟩⟩

private theorem loops_enabled_infinite (t : Bool) :
    {n | loops.Enabled (ωSequence.const loops.initial n) t}.Infinite := by
  rw [show {n | loops.Enabled (ωSequence.const loops.initial n) t} = Set.univ from
    Set.eq_univ_of_forall fun _ => loops_enabled t]
  exact Set.infinite_univ

-- Firing `true` forever is not fair: `false` is enabled at every position and never fires.
example : ¬loops.IsFairFiringSequence (ωSequence.const true) := fun h =>
  (loops_firing _).isFairFiringSequence_iff.mp h false (loops_enabled_infinite false) <|
    Set.finite_empty.subset fun _ hm => Bool.noConfusion (show true = false from hm)

-- It is fair with respect to the family holding only the pair, whose member `true` fires, although
-- its member `false` is enabled infinitely often too, and with respect to the family `{{true}}`.
example : loops.IsFairFiringSequenceFor {Set.univ} (ωSequence.const true) :=
  ⟨_, loops_firing _, fun _ hA _ n => ⟨n, le_rfl, hA ▸ Set.mem_univ _⟩⟩

example : loops.IsFairFiringSequenceFor {{true}} (ωSequence.const true) :=
  ⟨_, loops_firing _, fun _ hA _ n => ⟨n, le_rfl, hA ▸ rfl⟩⟩

-- The two transitions taken in turn.
private def alternate : ωSequence Bool := ⟨fun n => decide (n % 2 = 0)⟩

private theorem loops_fair : loops.IsFairFiringSequence alternate :=
  ⟨_, loops_firing _, fun t _ n => by
    cases t
    · exact ⟨2 * n + 1, by omega, by simp [alternate, DFunLike.coe]⟩
    · exact ⟨2 * n, by omega, by simp [alternate, DFunLike.coe]⟩⟩

example : loops ∈ fairNonterminationProblem Unit Bool := ⟨_, loops_fair⟩

-- A fair sequence is fair with respect to the family of all singletons.
example : (loops, Set.range singleton) ∈ familyFairNonterminationProblem Unit Bool :=
  ⟨_, isFairFiringSequenceFor_range_singleton.mpr loops_fair⟩

-- One token, which `true` puts back and `false` removes.
private def drain : MarkedPlaceTransitionNet Unit Bool where
  nonempty := ⟨.inl ()⟩
  input _ _ := 1
  output t _ := if t then 1 else 0
  initial _ := 1

-- Without a fairness condition `true` can fire forever, so the empty family gives a positive
-- instance.
example : (drain, ∅) ∈ familyFairNonterminationProblem Unit Bool :=
  ⟨ωSequence.const true, ωSequence.const drain.initial,
    ⟨rfl, fun _ => ⟨fun _ => le_rfl, fun _ => rfl⟩⟩, fun _ hA => hA.elim⟩

-- An infinite firing sequence keeps the token.
private theorem drain_marking {M : ωSequence (Marking Unit)} {σ : ωSequence Bool}
    (h : drain.IsInfiniteFiringSequence M σ) (n : ℕ) : M n () = 1 := by
  induction n with
  | zero => rw [h.start]; rfl
  | succ n ih =>
    have hout := (h.execution n).2 ()
    have hin := (h.execution (n + 1)).1 ()
    simp only [drain, ih] at hout hin
    split at hout <;> omega

-- So it enables `false` at every position and never fires it: no infinite sequence is fair.
example : drain ∉ fairNonterminationProblem Unit Bool := by
  rintro ⟨σ, M, h, hfair⟩
  obtain ⟨n, -, hn⟩ := hfair false (fun n => ⟨n, le_rfl, (actionClassEnabled_toLTS_iff _ _ _).mpr
    ⟨false, rfl, fun _ => (drain_marking h n).ge⟩⟩) 0
  have hout := (h.execution n).2 ()
  rw [show σ n = false from hn, drain_marking h, drain_marking h] at hout
  exact absurd hout (by decide)

-- A net without transitions has no infinite firing sequence at all.
example (N : MarkedPlaceTransitionNet Unit (Fin 0)) (F : Set (Set (Fin 0))) :
    N ∉ fairNonterminationProblem Unit (Fin 0) ∧
      (N, F) ∉ familyFairNonterminationProblem Unit (Fin 0) :=
  ⟨fun ⟨σ, _⟩ => (σ 0).elim0, fun ⟨σ, _⟩ => (σ 0).elim0⟩

-- A transition that takes the only token fires once, so no family gives a positive instance.
private def once : MarkedPlaceTransitionNet Unit Unit where
  nonempty := ⟨.inl ()⟩
  input _ _ := 1
  output _ _ := 0
  initial _ := 1

example (F : Set (Set Unit)) : (once, F) ∉ familyFairNonterminationProblem Unit Unit := by
  rintro ⟨σ, M, h, -⟩
  have hout : M 1 () = M 0 () - 1 + 0 := (h.execution 0).2 ()
  have hin : 1 ≤ M 1 () := (h.execution 1).1 ()
  rw [show M 0 = once.initial from h.start] at hout
  exact absurd (hout ▸ hin) (by decide)

end Cslib.PlaceTransitionNetFairFiringTest
