/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.List.Induction

/-!
# TO-security for intransitive policies

A state-observed machine gives each domain an observation at every state. Its actions can
transmit the acting domain's view to other domains. `StateObservedMachine.TOSecure` compares
runs from the initial state by the information transmitted to each domain.

## References

* [S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, *The Complexity of Intransitive
  Noninterference* (IEEE S&P 2011, §§II.A, II.B and II.F)][eggert2011complexity].
* [R. van der Meyden, *What, Indeed, is Intransitive Noninterference? (Preliminary Report)*
  (UNSW, 6 February 2007, §§2–3)][vandermeyden2007preliminary].
-/

@[expose] public section

namespace Cslib.Security

/-- **Noninterference policy.** `allows u v` means that `u` may influence `v`. Each domain may
influence itself; no transitivity condition is imposed.

Source: [S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, *The Complexity of Intransitive
Noninterference* (IEEE S&P 2011, §II.A)][eggert2011complexity]. -/
structure NoninterferencePolicy (D : Type*) where
  /-- Permitted flows, from sender to recipient. -/
  allows : D → D → Prop
  /-- Every domain may send to itself. -/
  refl (u : D) : allows u u

/-- **State-observed machine.** The automaton supplies the initial state `start` and the
transition `tr`. Its `mtr s α` runs the list of actions `α` from `s` in order. Observations
are indexed by state and domain, not by state and action.

Source: [S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, *The Complexity of Intransitive
Noninterference* (IEEE S&P 2011, §II.B)][eggert2011complexity]. -/
structure StateObservedMachine (S A O D : Type*) extends Automata.DA S A where
  /-- What a domain observes in a state. -/
  obs : S → D → O
  /-- The domain performing each action. -/
  dom : A → D

namespace StateObservedMachine

variable {S A O D : Type*} (M : StateObservedMachine S A O D)

/-- **Finite-state machine.** We count the entire signature: the disjoint union of states,
actions, domains and observations must be finite. Only the types of the machine matter here. -/
def IsFiniteState (_M : StateObservedMachine S A O D) : Prop :=
  Finite (S ⊕ A ⊕ D ⊕ O)

/-- **Finite-state criterion**, derived here. All four types must be finite, including the
observation type, whether or not every observation occurs on a run. -/
theorem isFiniteState_iff : M.IsFiniteState ↔ Finite S ∧ Finite A ∧ Finite D ∧ Finite O := by
  unfold IsFiniteState
  constructor
  · intro h
    have : Finite (A ⊕ D ⊕ O) := Finite.sum_right S
    have : Finite (D ⊕ O) := Finite.sum_right A
    exact ⟨Finite.sum_left (A ⊕ D ⊕ O), Finite.sum_left (D ⊕ O), Finite.sum_left O,
      Finite.sum_right D⟩
  · rintro ⟨hS, hA, hD, hO⟩
    infer_instance

open Classical in
/-- **Absorptive concatenation.** Append `x` unless it already ends `xs`. In particular the
empty list absorbs nothing, and earlier repetitions in `xs` are left untouched.

Source: [R. van der Meyden, *What, Indeed, is Intransitive Noninterference? (Preliminary Report)*
(UNSW, 6 February 2007, §2)][vandermeyden2007preliminary]. -/
noncomputable def absorptiveConcat {X : Type*} (xs : List X) (x : X) : List X :=
  if xs.getLast? = some x then xs else xs ++ [x]

open Classical in
/-- **View of a domain.** Start with `u`'s initial observation. Record each of its own actions
(`Sum.inl`) and, after every action by any domain, its new observation (`Sum.inr`), absorbing
an adjacent repetition. An intervening action of `u` separates even equal observations.

The displayed recurrences in both sources below observe the state *before* the action. We use
instead the timing of the preliminary report's Example 1, which includes the observation at
the end of the run. The corresponding recurrence is derived here in `view_append_singleton`.

Source: [R. van der Meyden, *What, Indeed, is Intransitive Noninterference? (Preliminary Report)*
(UNSW, 6 February 2007, §2, including Example 1)][vandermeyden2007preliminary];
[S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, *The Complexity of Intransitive
Noninterference* (IEEE S&P 2011, §II.F)][eggert2011complexity]. -/
noncomputable def view (u : D) (α : List A) : List (A ⊕ O) :=
  (α.foldl step (M.start, [.inr (M.obs M.start u)])).2
where
  step (p : S × List (A ⊕ O)) (a : A) : S × List (A ⊕ O) :=
    let t := M.tr p.1 a
    let v := if M.dom a = u then p.2 ++ [.inl a] else p.2
    (t, absorptiveConcat v (.inr (M.obs t u)))

@[simp]
theorem view_nil (u : D) : M.view u [] = [.inr (M.obs M.start u)] := rfl

open Classical in
/-- **View after one more action**, derived here. The last observation is taken at the state
reached by the entire extended run, even when the last action belongs to another domain. -/
theorem view_append_singleton (u : D) (α : List A) (a : A) :
    M.view u (α ++ [a]) =
      absorptiveConcat (if M.dom a = u then M.view u α ++ [.inl a] else M.view u α)
        (.inr (M.obs (M.mtr M.start (α ++ [a])) u)) := by
  have h := List.foldl_hom Prod.fst (g₁ := view.step M u) (g₂ := M.tr)
    (l := α) (init := (M.start, [.inr (M.obs M.start u)])) (fun _ _ => rfl)
  rw [view, List.foldl_append, FLTS.mtr_concat_eq, FLTS.mtr, h]
  rfl

/-- **Transmitted information.** The initial observation is a leaf. A transmission forms a
triple of the previous information, the sender's view and the action.

Source: [S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, *The Complexity of Intransitive
Noninterference* (IEEE S&P 2011, §II.F)][eggert2011complexity]. -/
inductive Transmission (A O : Type*) where
  | initial (o : O)
  | send (previous : Transmission A O) (senderView : List (A ⊕ O)) (action : A)

variable (policy : NoninterferencePolicy D)

open Classical in
/-- **The function $\mathrm{to}_u$.** Initialize the record with `u`'s observation at `start`.
Ignore actions whose domains may not influence `u`. Each other action transmits its domain's
view of the prefix *excluding* the action, together with the action itself.

Source: [R. van der Meyden, *What, Indeed, is Intransitive Noninterference? (Preliminary Report)*
(UNSW, 6 February 2007, §3, after Example 3)][vandermeyden2007preliminary]. -/
noncomputable def transmitted (u : D) (α : List A) : Transmission A O :=
  List.reverseRec (motive := fun _ : List A => Transmission A O) (.initial (M.obs M.start u))
    (fun β a prev =>
      if policy.allows (M.dom a) u then .send prev (M.view (M.dom a) β) a else prev) α

@[simp]
theorem transmitted_nil (u : D) :
    M.transmitted policy u [] = .initial (M.obs M.start u) := by
  simp only [transmitted, List.reverseRec_nil]

open Classical in
theorem transmitted_append_singleton (u : D) (α : List A) (a : A) :
    M.transmitted policy u (α ++ [a]) =
      if policy.allows (M.dom a) u then
        .send (M.transmitted policy u α) (M.view (M.dom a) α) a
      else M.transmitted policy u α := by
  simp only [transmitted, List.reverseRec_concat]

/-- **TO-security.** For every domain and every pair of action sequences, equality of the
information transmitted to that domain implies equality of its final observations when both
sequences start at the initial state. This uses the post-action convention of `view` and does
not require a finite machine.

Source: [S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, *The Complexity of Intransitive
Noninterference* (IEEE S&P 2011, §II.F, Definition 4)][eggert2011complexity];
[R. van der Meyden, *What, Indeed, is Intransitive Noninterference? (Preliminary Report)*
(UNSW, 6 February 2007, §3, after Example 3)][vandermeyden2007preliminary]. -/
def TOSecure : Prop :=
  ∀ (u : D) (α β : List A), M.transmitted policy u α = M.transmitted policy u β →
    M.obs (M.mtr M.start α) u = M.obs (M.mtr M.start β) u

end StateObservedMachine

end Cslib.Security
