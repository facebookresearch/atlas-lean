/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.ProphecyVariable

/-!
# Tests for adding a prophecy variable

The conditions are satisfiable and not vacuous:

* the trivial extension, whose prophecy component is the one-element type and whose initial
  states, steps and behaviors are those of the original pulled back along the projection,
  satisfies every condition;
* an extension whose prophecy component is empty fails P6's nonemptiness half over a nonempty
  state space, so the definition is not satisfied by every candidate;
* an extension that keeps the trivial component but drops a reachable initial state fails
  P2(b), and one that adds a step between two distinct original states without a matching step
  below fails P3;
* over a Boolean prophecy component, a guessing extension satisfies every condition while
  failing the forward condition of history variables, so P4 is genuinely the time-reversed
  one; a variant of it fails P4; and a natural-number prophecy component fails the finiteness
  half of P6 while satisfying everything else.
-/

namespace Cslib.AbadiLamport

set_option autoImplicit false

/-! ### The trivial prophecy variable -/

section Trivial

variable {E I : Type*} (states : Set (E × I)) (F : Set states) (N : states → states → Prop)
  (L : Set (ℕ → states))

/-- The state space of the trivial extension: the states of the original with a one-element
prophecy component. -/
def trivialStates : Set (E × (I × Unit)) := {x | (x.1, x.2.1) ∈ states}

/-- The projection of the trivial extension onto the original state space. -/
def trivialProj (a : trivialStates states) : states := ⟨(a.val.1, a.val.2.1), a.property⟩

/-- The initial states of the trivial extension: those over an initial state. -/
def trivialInitial : Set (trivialStates states) := {a | trivialProj states a ∈ F}

/-- The steps of the trivial extension: those over a step of the original. -/
def trivialNext (a b : trivialStates states) : Prop :=
  N (trivialProj states a) (trivialProj states b)

/-- The behaviors of the trivial extension: those whose projection is a behavior. -/
def trivialSupp : Set (ℕ → trivialStates states) :=
  {σ | (fun i => trivialProj states (σ i)) ∈ L}

/-- The projection of the trivial extension is a bijection onto the original state space. -/
theorem trivialProj_surjective : Function.Surjective (trivialProj (I := I) states) := by
  intro s
  refine ⟨⟨(s.val.1, (s.val.2, ())), ?_⟩, ?_⟩
  · show (s.val.1, s.val.2) ∈ states
    simp
  · ext <;> rfl

/-- The fibre of the projection over a state is the single state above it. -/
theorem trivialProj_fiber (s : states) (hs : ((s.val.1, s.val.2) : E × I) ∈ states) :
    {a : trivialStates states | trivialProj states a = s} =
      {(⟨(s.val.1, (s.val.2, ())), hs⟩ : trivialStates states)} := by
  ext a
  constructor
  · rintro (rfl : trivialProj states a = s)
    obtain ⟨⟨e, i, u⟩, ha⟩ := a
    cases u
    rfl
  · rintro rfl
    show trivialProj states _ = s
    ext <;> rfl

/-- **The trivial extension adds a prophecy variable.** Its prophecy component is the
one-element type, and its initial states, steps and behaviors are those of the original pulled
back along the projection. -/
theorem isProphecyVariable_trivial :
    IsProphecyVariable states F N L (trivialStates states) (trivialInitial states F)
      (trivialNext states N) (trivialSupp states L) (trivialProj states) where
  proj _ := rfl
  initial_proj _ ha := ha
  initial_reach a ha := ⟨a, ha, Relation.ReflTransGen.refl⟩
  step _ _ hab := Or.inl hab
  back s t hst b hb := by
    have hs : ((s.val.1, s.val.2) : E × I) ∈ states := by simp
    refine ⟨⟨(s.val.1, (s.val.2, ())), hs⟩, b, ?_, ?_, Relation.ReflTransGen.refl⟩
    · ext <;> rfl
    · show N (trivialProj states _) (trivialProj states b)
      have hproj : trivialProj states (⟨(s.val.1, (s.val.2, ())), hs⟩ : trivialStates states)
          = s := by ext <;> rfl
      rw [hproj, hb]
      exact hst
  supplementary _ := Iff.rfl
  fiber_finite s := by
    have hs : ((s.val.1, s.val.2) : E × I) ∈ states := by simp
    rw [trivialProj_fiber states s hs]
    exact Set.finite_singleton _
  fiber_nonempty s := by
    have hs : ((s.val.1, s.val.2) : E × I) ∈ states := by simp
    rw [trivialProj_fiber states s hs]
    exact Set.singleton_nonempty _

end Trivial

/-! ### The conditions have content -/

section Empty

variable {E I : Type*} (states : Set (E × I)) (F : Set states) (N : states → states → Prop)
  (L : Set (ℕ → states))

/-- With an empty prophecy component there is no state above any state, so P6's nonemptiness
half fails whenever the original state space is nonempty: not every candidate extension adds a
prophecy variable. -/
theorem not_isProphecyVariable_empty (s : states)
    (statesP : Set (E × (I × Empty))) (FP : Set statesP)
    (NP : statesP → statesP → Prop) (LP : Set (ℕ → statesP)) (π : statesP → states) :
    ¬ IsProphecyVariable states F N L statesP FP NP LP π := by
  intro h
  obtain ⟨a, -⟩ := h.fiber_nonempty s
  exact a.val.2.2.elim

end Empty

section Content

/-- A two-state original specification: the visible component is `Bool`, there is no internal
component, every state is a state, `false` is initial, and the only step goes from `false` to
`true`. -/
def twoStates : Set (Bool × Unit) := Set.univ

/-- Its initial states: the one over `false`. -/
def twoInitial : Set twoStates := {s | s.val.1 = false}

/-- Its only step: from `false` to `true`. -/
def twoNext (s t : twoStates) : Prop := s.val.1 = false ∧ t.val.1 = true

/-- Its supplementary property: every behavior. -/
def twoSupp : Set (ℕ → twoStates) := Set.univ

/-- The state over `false`. -/
def twoFalse : twoStates := ⟨(false, ()), Set.mem_univ _⟩

/-- The state over `true`. -/
def twoTrue : twoStates := ⟨(true, ()), Set.mem_univ _⟩

/-- **P2(b) has content.** The trivial extension with no initial state at all fails it: the
state over `false` projects to an initial state, but no chain of steps reaches it from an
initial state of the extension. -/
theorem not_isProphecyVariable_noInitial :
    ¬ IsProphecyVariable twoStates twoInitial twoNext twoSupp (trivialStates twoStates) ∅
      (trivialNext twoStates twoNext) (trivialSupp twoStates twoSupp)
      (trivialProj twoStates) := by
  intro h
  have hfalse : trivialProj twoStates ⟨(false, ((), ())), Set.mem_univ _⟩ ∈ twoInitial := rfl
  obtain ⟨a₀, ha₀, -⟩ := h.initial_reach _ hfalse
  exact ha₀

/-- **P3 has content.** The trivial extension with every pair a step fails it: it has a step
from the state over `true` to the state over `false`, which neither projects to a step of the
original nor is a stutter. -/
theorem not_isProphecyVariable_extraStep :
    ¬ IsProphecyVariable twoStates twoInitial twoNext twoSupp (trivialStates twoStates)
      (trivialInitial twoStates twoInitial) (fun _ _ => True)
      (trivialSupp twoStates twoSupp) (trivialProj twoStates) := by
  intro h
  have hstep := h.step ⟨(true, ((), ())), Set.mem_univ _⟩ ⟨(false, ((), ())), Set.mem_univ _⟩
    trivial
  rcases hstep with hN | heq
  · exact absurd hN.1 (by decide)
  · have : (true : Bool) = false := congrArg (fun s : twoStates => s.val.1) heq
    exact absurd this (by decide)

end Content

/-! ### P4 and P6 have content -/

section Prophecy

/-- The two-state specification with a Boolean prophecy component: every pair is a state. -/
def boolStates : Set (Bool × (Unit × Bool)) := Set.univ

/-- The projection of `boolStates` onto the two-state specification. -/
def boolProj (a : boolStates) : twoStates := ⟨(a.val.1, a.val.2.1), Set.mem_univ _⟩

/-- The initial states of `boolStates`: those over `false`. -/
def boolInitial : Set boolStates := {a | a.val.1 = false}

/-- The behaviors of `boolStates`: every behavior. -/
def boolSupp : Set (ℕ → boolStates) := Set.univ

/-- Steps that guess: only the state over `false` whose prophecy is `false` takes a step, to
either state over `true`. -/
def guessNext (a b : boolStates) : Prop := a.val.1 = false ∧ a.val.2.2 = false ∧ b.val.1 = true

/-- **A prophecy variable that is not a history variable.** The guessing extension adds a
prophecy variable: every state over `true` is reached backwards from the state over `false`
that predicted the step. -/
theorem isProphecyVariable_guess :
    IsProphecyVariable twoStates twoInitial twoNext twoSupp boolStates boolInitial guessNext
      boolSupp boolProj where
  proj _ := rfl
  initial_proj _ ha := ha
  initial_reach a ha := ⟨a, ha, Relation.ReflTransGen.refl⟩
  step _ _ h := Or.inl ⟨h.1, h.2.2⟩
  back s t hst b hb := by
    refine ⟨⟨(false, ((), false)), Set.mem_univ _⟩, b, ?_, ⟨rfl, rfl, ?_⟩,
      Relation.ReflTransGen.refl⟩
    · exact Subtype.ext (Prod.ext hst.1.symm rfl)
    · exact (congrArg (fun x : twoStates => x.val.1) hb).trans hst.2
  supplementary _ := ⟨fun _ => trivial, fun _ => trivial⟩
  fiber_finite s := by
    refine ((Set.finite_singleton
      (⟨(s.val.1, (s.val.2, true)), Set.mem_univ _⟩ : boolStates)).insert
      ⟨(s.val.1, (s.val.2, false)), Set.mem_univ _⟩).subset ?_
    rintro ⟨⟨e, u, p⟩, hp⟩ (rfl : boolProj _ = s)
    cases p <;> simp [boolProj]
  fiber_nonempty s := ⟨⟨(s.val.1, (s.val.2, false)), Set.mem_univ _⟩, rfl⟩

/-- The guessing extension fails the forward condition of history variables: the state over
`false` that predicts no step cannot simulate the step from `false` to `true`. -/
theorem not_forward_guess :
    ¬ ∀ s t : twoStates, twoNext s t → ∀ a : boolStates, boolProj a = s →
      ∃ b, guessNext a b ∧ boolProj b = t := by
  intro h
  obtain ⟨b, hb, -⟩ := h twoFalse twoTrue ⟨rfl, rfl⟩ ⟨(false, ((), true)), Set.mem_univ _⟩ rfl
  exact absurd hb.2.1 (by decide)

/-- Steps that miss: only states over `false` take a step, and only to the state over `true`
whose prophecy is `false`. -/
def missNext (a b : boolStates) : Prop := a.val.1 = false ∧ b.val.1 = true ∧ b.val.2.2 = false

/-- **P4 has content.** The missing extension fails it: the state over `true` whose prophecy is
`true` is not reached backwards from any state over `false`. -/
theorem not_isProphecyVariable_miss :
    ¬ IsProphecyVariable twoStates twoInitial twoNext twoSupp boolStates boolInitial missNext
      boolSupp boolProj := by
  intro h
  obtain ⟨a, b₀, -, hstep, hchain⟩ :=
    h.back twoFalse twoTrue ⟨rfl, rfl⟩ ⟨(true, ((), true)), Set.mem_univ _⟩ rfl
  rcases Relation.ReflTransGen.cases_tail hchain with rfl | ⟨c, -, hc⟩
  · exact absurd hstep.2.2 (by decide)
  · have hc1 : c.val.1 = true := congrArg (fun x : twoStates => x.val.1) hc.2
    exact absurd (hc1.symm.trans hc.1.1) (by decide)

/-- The two-state specification with a natural-number prophecy component: every pair is a
state. -/
def natStates : Set (Bool × (Unit × ℕ)) := Set.univ

/-- The projection of `natStates` onto the two-state specification. -/
def natProj (a : natStates) : twoStates := ⟨(a.val.1, a.val.2.1), Set.mem_univ _⟩

/-- **P6 has content beyond nonemptiness.** With every natural number as a prophecy and the
original's initial states, steps and behaviors pulled back, every condition but finiteness
holds, and finiteness fails: infinitely many states lie over `false`. -/
theorem not_isProphecyVariable_infinite :
    ¬ IsProphecyVariable twoStates twoInitial twoNext twoSupp natStates
      {a | natProj a ∈ twoInitial} (fun a b => twoNext (natProj a) (natProj b))
      {σ | (fun i => natProj (σ i)) ∈ twoSupp} natProj := by
  intro h
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (⟨(false, ((), n)), Set.mem_univ _⟩ : natStates)) ?_ (fun _ => rfl)
    (h.fiber_finite twoFalse)
  intro m n hmn
  exact congrArg (fun a : natStates => a.val.2.2) hmn

end Prophecy

/-! ### Axiom audit -/

#print axioms IsProphecyVariable
#print axioms ProphecyStutter
#print axioms IsProphecyVariable.back_proj
#print axioms ProphecyStutter.proj_eq_of_reflTransGen
#print axioms IsProphecyVariable.visible_eq
#print axioms isProphecyVariable_trivial
#print axioms not_isProphecyVariable_empty
#print axioms not_isProphecyVariable_noInitial
#print axioms not_isProphecyVariable_extraStep
#print axioms isProphecyVariable_guess
#print axioms not_forward_guess
#print axioms not_isProphecyVariable_miss
#print axioms not_isProphecyVariable_infinite

end Cslib.AbadiLamport
