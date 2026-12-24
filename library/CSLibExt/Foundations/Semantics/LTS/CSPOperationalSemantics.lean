/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# The operational semantics of CSP

Process variables are scoped by the type of free identifiers. Data binding in a prefix is
represented by a continuation indexed by the communication. The resulting transition system
uses the labels of `Cslib.LTS.cspObservations`.
-/

@[expose] public section

namespace Cslib.CSP

universe u v

/-- A CSP renaming relates each ordinary event to at least one ordinary event. It need not be
functional, injective or surjective. -/
structure Renaming (Event : Type u) where
  rel : Event → Event → Prop
  total : ∀ a, ∃ b, rel a b

variable {Event : Type u}

/-- Extend a relation by the identity exactly on the complement of its domain. -/
def Renaming.complete (R : Event → Event → Prop) : Renaming Event where
  rel a b := R a b ∨ (¬ ∃ c, R a c) ∧ b = a
  total a := by
    by_cases h : ∃ b, R a b
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, .inl hb⟩
    · exact ⟨a, .inr ⟨h, rfl⟩⟩

/-- CSP terms over an ordinary event alphabet, with free process identifiers in `V`.
`extended = False` gives the process grammar; `True` also admits the terminated constant $Ω$.
The constants `stop` and `skip` denote deadlock and successful termination. In `mu`, `none`
is the newly bound identifier and `some x` refers to an outer identifier.

A prefix specifies its set of communications and, for each member, the continuation after
substitution of the communicated data. Alongside binary internal and external choice,
`indexed` gives internal choice over the range of any nonempty family (possibly infinite).
`parallel` synchronizes on a set of ordinary events, `hide` conceals such a set, `rename`
uses a total relation on ordinary events and `seq` composes processes in sequence.

Source: [A. W. Roscoe, *The Theory and Practice of Concurrency*
(2005 revision, §§3.2.3, 7.3)][Roscoe1997] (not read; unverified). -/
inductive Term (Event : Type u) (extended : Prop) : Type v → Type (max u (v + 1)) where
  | var {V} (x : V) : Term Event extended V
  | stop {V} : Term Event extended V
  | skip {V} : Term Event extended V
  | omega {V} (h : extended) : Term Event extended V
  | prefix {V} (comms : Set Event) (subs : comms → Term Event extended V) : Term Event extended V
  | internal {V} (P Q : Term Event extended V) : Term Event extended V
  | indexed {V} {ι : Type v} [Nonempty ι] (S : ι → Term Event extended V) : Term Event extended V
  | external {V} (P Q : Term Event extended V) : Term Event extended V
  | parallel {V} (P : Term Event extended V) (X : Set Event) (Q : Term Event extended V) :
      Term Event extended V
  | hide {V} (P : Term Event extended V) (B : Set Event) : Term Event extended V
  | rename {V} (P : Term Event extended V) (R : Renaming Event) : Term Event extended V
  | seq {V} (P Q : Term Event extended V) : Term Event extended V
  | mu {V} (body : Term Event extended (Option V)) : Term Event extended V

variable {e d : Prop} {V : Type v}

/-- Traverse a term from context `V` to `W`, possibly extending the grammar. For each free
identifier the environment supplies its replacement given the inclusion of `W` into the current
context `X`. Crossing a binder extends the inclusion by `some` and preserves the bound `none`. -/
def Term.subst {V W : Type v} (h : e → d) (σ : ∀ {X : Type v}, (W → X) → V → Term Event d X) :
    Term Event e V → Term Event d W
  | .var x => σ id x
  | .stop => .stop
  | .skip => .skip
  | .omega he => .omega (h he)
  | .prefix A k => .prefix A fun a => (k a).subst h σ
  | .internal P Q => .internal (P.subst h σ) (Q.subst h σ)
  | @Term.indexed _ _ _ ι _ S => .indexed fun i : ι => (S i).subst h σ
  | .external P Q => .external (P.subst h σ) (Q.subst h σ)
  | .parallel P X Q => .parallel (P.subst h σ) X (Q.subst h σ)
  | .hide P B => .hide (P.subst h σ) B
  | .rename P R => .rename (P.subst h σ) R
  | .seq P Q => .seq (P.subst h σ) (Q.subst h σ)
  | .mu P => .mu (P.subst h fun f => fun
      | none => .var (f none)
      | some x => σ (f ∘ some) x)

/-- Regard a closed term in any process context, optionally extending the grammar with $Ω$. -/
def Term.weaken (P : Term Event e PEmpty.{v + 1}) (h : e → d) : Term Event d V :=
  P.subst h fun _ x => nomatch x

/-- A state is a closed term of the extended grammar. -/
abbrev State (Event : Type u) := Term.{u, v} Event True PEmpty

/-- Unfold a closed recursion once by substituting it for the sole free identifier of its body. -/
def unfoldMu (P : Term Event True (Option PEmpty.{v + 1})) : State.{u, v} Event :=
  P.subst id fun _ _ => (Term.mu P).weaken id

/-- One CSP step, generated inductively. `none` is silent, `some none` signals termination,
and `some (some a)` communicates an ordinary event. Neither `stop` nor $Ω$ can step.
`skip` terminates at $Ω$; a prefix communicates a member of its set and takes the corresponding
continuation. Internal choice silently selects a branch and recursion silently unfolds once.

* An external choice retains the other operand on a silent step and discards it on any
  observable step, including termination. Either operand can move.
* Sequencing propagates the first operand's silent and ordinary steps and turns its termination
  into a silent transfer to the second.
* Hiding makes precisely the designated ordinary events silent. Renaming replaces an ordinary
  event by any related event. Both preserve silent steps and terminate at $Ω$ on termination.
* In parallel, silent steps and ordinary events outside the synchronization set interleave;
  an event in the set requires both operands to perform it. Either operand can terminate
  silently, becoming $Ω$. Only two terminated operands can jointly signal termination.

Source: [A. W. Roscoe, *The Theory and Practice of Concurrency*
(2005 revision, §7.3)][Roscoe1997] (not read; unverified). -/
inductive Step : State.{u, v} Event → Option (Option Event) → State.{u, v} Event → Prop where
  | skip : Step .skip (some none) (.omega trivial)
  | prefix {A : Set Event} {k} {a : Event} (ha : a ∈ A) :
      Step (.prefix A k) (some (some a)) (k ⟨a, ha⟩)
  | internalLeft {P Q} : Step (.internal P Q) none P
  | internalRight {P Q} : Step (.internal P Q) none Q
  | indexed {ι : Type v} [Nonempty ι] {S} (i : ι) : Step (.indexed S) none (S i)
  | mu {P} : Step (.mu P) none (unfoldMu P)
  | externalTauLeft {P P' Q} (hp : Step P none P') : Step (.external P Q) none (.external P' Q)
  | externalTauRight {P Q Q'} (hq : Step Q none Q') : Step (.external P Q) none (.external P Q')
  | externalLeft {P P' Q a} (hp : Step P (some a) P') : Step (.external P Q) (some a) P'
  | externalRight {P Q Q' a} (hq : Step Q (some a) Q') : Step (.external P Q) (some a) Q'
  | seq {P P' Q x} (hp : Step P x P') (hx : x ≠ some none) : Step (.seq P Q) x (.seq P' Q)
  | seqTick {P P' Q} (hp : Step P (some none) P') : Step (.seq P Q) none Q
  | hideTau {P P' B} (hp : Step P none P') : Step (.hide P B) none (.hide P' B)
  | hideOutside {P P' B a} (hp : Step P (some (some a)) P') (ha : a ∉ B) :
      Step (.hide P B) (some (some a)) (.hide P' B)
  | hideInside {P P' B a} (hp : Step P (some (some a)) P') (ha : a ∈ B) :
      Step (.hide P B) none (.hide P' B)
  | hideTick {P P' B} (hp : Step P (some none) P') : Step (.hide P B) (some none) (.omega trivial)
  | renameTau {P P' R} (hp : Step P none P') : Step (.rename P R) none (.rename P' R)
  | renameEvent {P P' a b} {R : Renaming Event} (hp : Step P (some (some a)) P') (hab : R.rel a b) :
      Step (.rename P R) (some (some b)) (.rename P' R)
  | renameTick {P P' R} (hp : Step P (some none) P') :
      Step (.rename P R) (some none) (.omega trivial)
  | parallelTauLeft {P P' X Q} (hp : Step P none P') :
      Step (.parallel P X Q) none (.parallel P' X Q)
  | parallelTauRight {P X Q Q'} (hq : Step Q none Q') :
      Step (.parallel P X Q) none (.parallel P X Q')
  | parallelLeft {P P' X Q a} (hp : Step P (some (some a)) P') (ha : a ∉ X) :
      Step (.parallel P X Q) (some (some a)) (.parallel P' X Q)
  | parallelRight {P X Q Q' a} (hq : Step Q (some (some a)) Q') (ha : a ∉ X) :
      Step (.parallel P X Q) (some (some a)) (.parallel P X Q')
  | parallelSync {P P' X Q Q' a} (hp : Step P (some (some a)) P')
      (hq : Step Q (some (some a)) Q') (ha : a ∈ X) :
      Step (.parallel P X Q) (some (some a)) (.parallel P' X Q')
  | parallelTickLeft {P P' X Q} (hp : Step P (some none) P') :
      Step (.parallel P X Q) none (.parallel (.omega trivial) X Q)
  | parallelTickRight {P X Q Q'} (hq : Step Q (some none) Q') :
      Step (.parallel P X Q) none (.parallel P X (.omega trivial))
  | parallelDone {X} : Step (.parallel (.omega trivial) X (.omega trivial)) (some none)
      (.omega trivial)

/-- **The operational semantics of CSP.** For any alphabet of ordinary events the states are
closed terms, including the terminated constant $Ω$ in the extended syntax. The transitions
are exactly the derivable `Step` judgments, with silent action `none`, successful termination
`some none` and ordinary event `a` labelled `some (some a)`.

Source: [A. W. Roscoe, *The Theory and Practice of Concurrency*
(2005 revision, §§3.2.3, 7.3)][Roscoe1997] (not read; unverified). -/
def operationalSemantics (Event : Type u) : LTS (State.{u, v} Event) (Option (Option Event)) where
  Tr := Step

/-- If the domain of `R` covers the ordinary events enabled at `P`, completing `R` adds no
ordinary transitions of the renamed state: every such step must use an original pair of `R`.
This applies at each derivative when the domain covers all events the process can perform. -/
theorem rename_complete_iff {P Q : State.{u, v} Event} {R : Event → Event → Prop} {b : Event}
    (covers : ∀ a P', Step P (some (some a)) P' → ∃ c, R a c) :
    Step (.rename P (.complete R)) (some (some b)) Q ↔
      ∃ a P', Step P (some (some a)) P' ∧ R a b ∧ Q = .rename P' (.complete R) := by
  constructor
  · intro h
    cases h with
    | renameEvent hp hab =>
      exact ⟨_, _, hp, hab.resolve_right (fun h => h.1 (covers _ _ hp)), rfl⟩
  · rintro ⟨a, P', hp, hab, rfl⟩
    exact .renameEvent hp (.inl hab)

end Cslib.CSP
