/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.ForwardRefinement
public import Mathlib.Data.Set.Basic

/-!
# Refinement mappings with stuttering

A refinement mapping sends concrete states to abstract states. It preserves initial states and
maps every concrete next-state step to an abstract next-state step or to stuttering, where the
two abstract states are equal. The pointwise image of every concrete behavior is then an
abstract behavior.

A behavior is an infinite state sequence `σ` with `σ 0` initial in which every adjacent pair
is a next-state step or a stutter (`σ (i + 1) = σ i`), so constant, deadlock, and
stutter-forever sequences count as behaviors. There are no progress, fairness, seriality, or
determinism assumptions.

This is the safety half of Abadi and Lamport, *The existence of refinement mappings*,
Theoretical Computer Science 82(2), 1991, §2.3-§2.4 and Proposition 1 (step 1 of its proof):
conditions R2-R3 and soundness of refinement mappings for safety properties.

## Main definitions

- `MachineBehavior`: behaviors of a next-state relation, with stuttering allowed.
- `RefinementMapping`: refinement maps on invariant concrete states (R2-R3).
- `stutterLTS`: the LTS of next-state steps plus stuttering steps.

## Main statements

- `refmap_sound`: pointwise images of concrete behaviors are abstract behaviors.
- `refmap_sound_total`: soundness for total refinement maps (invariant `Set.univ`).
- `RefinementMapping.observed_inclusion`: observed-behavior inclusion when observations agree
  on mapped states (R1).
- `ForwardRefinement.toRefinementMapping`: forward refinements are refinement mappings over
  the unlabelled transition relations.
- `machineBehavior_iff_omegaExecution`: behaviors are executions of `stutterLTS`.

## Non-goals

The existence (completeness) direction of Proposition 1, all liveness (R4), and any comparison
of termination or divergence are out of scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTS

/-- A behavior of next-state relation `next` with initial states `initial`: an infinite state
sequence `σ` with `σ 0 ∈ initial` in which every adjacent pair `σ i`, `σ (i + 1)` is a `next`
step or a stutter (`σ (i + 1) = σ i`). Constant, deadlock, and stutter-forever sequences are
included as behaviors. -/
def MachineBehavior {S : Type*} (next : S → S → Prop) (initial : Set S)
    (sigma : ωSequence S) : Prop :=
  sigma 0 ∈ initial ∧ ∀ i, next (sigma i) (sigma (i + 1)) ∨ sigma (i + 1) = sigma i

/-- A refinement mapping (R2-R3) is defined on invariant concrete states. Every concrete
initial state satisfies the invariant and maps to an abstract initial state. Each concrete
`nextC` step from an invariant state stays in the invariant and maps to an abstract `nextA`
step or to equal abstract states (stuttering). -/
structure RefinementMapping {C A : Type*} (nextC : C → C → Prop) (nextA : A → A → Prop)
    (initialC : Set C) (initialA : Set A) (invariant : Set C) where
  mapState : {s // s ∈ invariant} → A
  initial_mem : ∀ s, s ∈ initialC → s ∈ invariant
  initial_map : ∀ s (hs : s ∈ initialC), mapState ⟨s, initial_mem s hs⟩ ∈ initialA
  step_mem : ∀ {s t}, s ∈ invariant → nextC s t → t ∈ invariant
  step_or_eq : ∀ {s t} (hs : s ∈ invariant) (h : nextC s t),
    nextA (mapState ⟨s, hs⟩) (mapState ⟨t, step_mem hs h⟩) ∨
      mapState ⟨t, step_mem hs h⟩ = mapState ⟨s, hs⟩

namespace RefinementMapping

/-- Every state of a concrete behavior satisfies the invariant. -/
theorem mem_invariant {C A : Type*} {nextC : C → C → Prop} {nextA : A → A → Prop}
    {initialC : Set C} {initialA : Set A} {invariant : Set C}
    (f : RefinementMapping nextC nextA initialC initialA invariant)
    {sigma : ωSequence C} (h : MachineBehavior nextC initialC sigma) (i : ℕ) :
    sigma i ∈ invariant := by
  induction i with
  | zero => exact f.initial_mem _ h.1
  | succ i ih =>
      rcases h.2 i with hstep | heq
      · exact f.step_mem ih hstep
      · rw [heq]
        exact ih

end RefinementMapping

/-- **Soundness of refinement mappings.** The pointwise image of every concrete behavior is an
abstract behavior: it starts in the abstract initial set, and every adjacent pair is an
abstract step or a stutter. -/
theorem refmap_sound {C A : Type*} {nextC : C → C → Prop} {nextA : A → A → Prop}
    {initialC : Set C} {initialA : Set A} {invariant : Set C}
    (f : RefinementMapping nextC nextA initialC initialA invariant)
    {sigma : ωSequence C} (h : MachineBehavior nextC initialC sigma) :
    ∃ hmem : ∀ i, sigma i ∈ invariant,
      MachineBehavior nextA initialA ⟨fun i => f.mapState ⟨sigma i, hmem i⟩⟩ := by
  refine ⟨fun i => f.mem_invariant h i, f.initial_map _ h.1, fun i => ?_⟩
  rcases h.2 i with hstep | heq
  · exact f.step_or_eq (f.mem_invariant h i) hstep
  · exact Or.inr (congrArg f.mapState (Subtype.ext heq))

/-- Soundness for total refinement maps, where the invariant is `Set.univ`. -/
theorem refmap_sound_total {C A : Type*} {nextC : C → C → Prop} {nextA : A → A → Prop}
    {initialC : Set C} {initialA : Set A} (f : C → A)
    (hinit : ∀ s, s ∈ initialC → f s ∈ initialA)
    (hstep : ∀ {s t}, nextC s t → nextA (f s) (f t) ∨ f t = f s)
    {sigma : ωSequence C} (h : MachineBehavior nextC initialC sigma) :
    MachineBehavior nextA initialA ⟨fun i => f (sigma i)⟩ := by
  let F : RefinementMapping nextC nextA initialC initialA Set.univ :=
    { mapState := fun s => f s.1,
      initial_mem := fun s _ => Set.mem_univ s,
      initial_map := fun s hs => hinit s hs,
      step_mem := fun _ _ => Set.mem_univ _,
      step_or_eq := fun _ hst => hstep hst }
  obtain ⟨hmem, hbeh⟩ := refmap_sound F h
  exact hbeh

namespace RefinementMapping

/-- Observed behaviors are included when both observation maps agree on mapped states (R1):
every observed concrete behavior is an observed abstract behavior. -/
theorem observed_inclusion {C A : Type*} {nextC : C → C → Prop} {nextA : A → A → Prop}
    {initialC : Set C} {initialA : Set A} {invariant : Set C} {V : Type*}
    (f : RefinementMapping nextC nextA initialC initialA invariant) (obsC : C → V)
    (obsA : A → V) (hR1 : ∀ s (hs : s ∈ invariant), obsA (f.mapState ⟨s, hs⟩) = obsC s)
    {sigma : ωSequence C} (h : MachineBehavior nextC initialC sigma) :
    ∃ tau, MachineBehavior nextA initialA tau ∧ ∀ i, obsA (tau i) = obsC (sigma i) := by
  obtain ⟨hmem, hbeh⟩ := refmap_sound f h
  exact ⟨_, hbeh, fun i => hR1 (sigma i) (hmem i)⟩

end RefinementMapping

namespace ForwardRefinement

/-- Every forward refinement is a refinement mapping over the unlabelled transition relations:
a concrete step witnessed by some label maps to an abstract step with the same label. -/
def toRefinementMapping {C A Label : Type*} {concrete : LTS C Label} {abstract : LTS A Label}
    {ci : Set C} {ai : Set A} {inv : Set C}
    (f : ForwardRefinement concrete abstract ci ai inv) :
    RefinementMapping concrete.UnlabelledTr abstract.UnlabelledTr ci ai inv :=
  { mapState := f.mapState,
    initial_mem := f.initial_mem,
    initial_map := f.initial_map,
    step_mem := fun hs h => Exists.elim h (fun _ hmu => f.step_mem hs hmu),
    step_or_eq := fun hs h =>
      Or.inl (Exists.elim h (fun mu hmu => ⟨mu, f.step_map hs hmu⟩)) }

/-- The pointwise image of a concrete behavior is an abstract behavior, by soundness applied
to the bridge `toRefinementMapping`. -/
theorem machineBehavior_image {C A Label : Type*} {concrete : LTS C Label}
    {abstract : LTS A Label} {ci : Set C} {ai : Set A} {inv : Set C}
    (f : ForwardRefinement concrete abstract ci ai inv) {sigma : ωSequence C}
    (h : MachineBehavior concrete.UnlabelledTr ci sigma) :
    ∃ hmem : ∀ i, sigma i ∈ inv,
      MachineBehavior abstract.UnlabelledTr ai
        ⟨fun i => f.toRefinementMapping.mapState ⟨sigma i, hmem i⟩⟩ :=
  refmap_sound f.toRefinementMapping h

end ForwardRefinement

/-- The LTS whose transitions are the `next` steps plus stuttering steps (equal states), with
trivial `Unit` labels. -/
def stutterLTS {S : Type*} (next : S → S → Prop) : LTS S Unit :=
  ⟨fun s _ t => next s t ∨ t = s⟩

/-- Behaviors are exactly the infinite executions of `stutterLTS` from initial states. -/
theorem machineBehavior_iff_omegaExecution {S : Type*} {next : S → S → Prop}
    {initial : Set S} {sigma : ωSequence S} :
    MachineBehavior next initial sigma ↔
      sigma 0 ∈ initial ∧ (stutterLTS next).OmegaExecution sigma (ωSequence.const ()) := by
  constructor
  · rintro ⟨h0, hstep⟩
    exact ⟨h0, hstep⟩
  · rintro ⟨h0, hex⟩
    exact ⟨h0, hex⟩

end Cslib.LTS
