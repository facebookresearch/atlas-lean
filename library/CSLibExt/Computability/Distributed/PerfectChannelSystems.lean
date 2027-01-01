/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.ChandyLamportSystem
public import CSLibExt.Computability.Distributed.LossyChannelSystems
public import Cslib.Foundations.Semantics.LTS.Relation

/-!
# State reachability in a perfect channel system

The label type `Operation Empty Unit M` has one channel and no visible actions.
Its only internal action, `action none`, represents a skip. The word in a configuration
lists the oldest message first.
-/

@[expose] public section

namespace Cslib.Distributed.PerfectChannelSystems

open LossyChannelSystems

variable {S M : Type*}

/-- **Perfect channel transitions.** For finite control states and a finite message alphabet,
every step follows a table edge to its target state. Sending appends the message on the right.
Receiving removes a matching leftmost message and is disabled otherwise. A skip preserves
the word. Finiteness restricts the system parameters and is unnecessary for the step rules.

Source: Stephan Spengler, "Reachability and Safety Games under TSO Semantics", GandALF 2024,
EPTCS 409 (2024), doi:10.4204/EPTCS.409.14, arXiv:2411.00847v1, Section 2, Perfect Channel
Systems, p. 156 (not read; unverified). -/
def lts [_hS : Finite S] [_hM : Finite M] (δ : Finset (S × Operation Empty Unit M × S)) :
    LTS (S × List M) (Operation Empty Unit M) where
  Tr x op y := (x.1, op, y.1) ∈ δ ∧
    match op with
    | .send _ m => y.2 = x.2 ++ [m]
    | .receive _ m => x.2 = m :: y.2
    | .action _ => y.2 = x.2

variable [Finite S] [Finite M] (δ : Finset (S × Operation Empty Unit M × S))

/-- **Single steps.** For finite states and messages, forgetting the label allows exactly
the sends, receives and skips authorized by the table with the indicated word updates. -/
theorem unlabelledTr_iff (x y : S × List M) :
    (lts δ).UnlabelledTr x y ↔
      (∃ m, (x.1, .send () m, y.1) ∈ δ ∧ y.2 = x.2 ++ [m]) ∨
      (∃ m, (x.1, .receive () m, y.1) ∈ δ ∧ x.2 = m :: y.2) ∨
      ((x.1, .action none, y.1) ∈ δ ∧ y.2 = x.2) := by
  constructor
  · rintro ⟨op, edge, word⟩
    cases op with
    | send _ m => exact Or.inl ⟨m, edge, word⟩
    | receive _ m => exact Or.inr (Or.inl ⟨m, edge, word⟩)
    | action a =>
      cases a with
      | none => exact Or.inr (Or.inr ⟨edge, word⟩)
      | some a => exact a.elim
  · rintro (⟨m, edge, word⟩ | ⟨m, edge, word⟩ | ⟨edge, word⟩)
    · exact ⟨.send () m, edge, word⟩
    · exact ⟨.receive () m, edge, word⟩
    · exact ⟨.action none, edge, word⟩

/-- **One reliable channel.** Realize each table edge as an event of the unique process
in a Chandy–Lamport system, with the same control endpoints and a single channel from
that process to itself. A skip becomes an internal event. The process starts in `s₀`. -/
def toChandyLamport (s₀ : S) : ChandyLamport.System Unit Unit S M where
  src _ := ()
  tgt _ := ()
  init _ := s₀
  events := {e | ∃ t ∈ δ, e = ⟨(), t.1, t.2.2, match t.2.1 with
    | .send _ m => .send () m
    | .receive _ m => .recv () m
    | .action _ => .internal⟩}
  src_eq_of_send _ _ _ _ _ := rfl
  tgt_eq_of_recv _ _ _ _ _ := rfl

/-- **Reliable FIFO steps.** For finite control and message types, a perfect step is
equivalent to a step of the single-process Chandy–Lamport system between the corresponding
constant state and channel maps. The source word is arbitrary. -/
theorem unlabelledTr_iff_chandyLamport (x y : S × List M) :
    (lts δ).UnlabelledTr x y ↔
      (toChandyLamport δ x.1).lts.UnlabelledTr
        ⟨fun _ => x.1, fun _ => x.2⟩ ⟨fun _ => y.1, fun _ => y.2⟩ := by
  obtain ⟨s, w⟩ := x
  obtain ⟨t, v⟩ := y
  constructor
  · rintro ⟨op, edge, word⟩
    refine ⟨_, ⟨(s, op, t), edge, rfl⟩, ⟨rfl, ?_⟩, ?_⟩
    · cases op <;> simp_all
    · apply ChandyLamport.GlobalState.ext
      · funext i
        cases i
        rfl
      · funext i
        cases i
        cases op <;> simp_all [ChandyLamport.GlobalState.next]
  · rintro ⟨_, ⟨⟨pre, op, post⟩, edge, rfl⟩, ⟨hpre, enabled⟩, next⟩
    have hpost : t = post := congrArg (fun z => z.state ()) next
    have word := congrArg (fun z => z.chan ()) next
    change s = pre at hpre
    subst pre post
    refine ⟨op, edge, ?_⟩
    cases op with
    | send _ m => exact word
    | action _ => exact word
    | receive _ m =>
      obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.mp (enabled () m rfl)
      exact congrArg (List.cons m) word.symm

/-- **Embedding a perfect step.** For the same finite states, messages and transition
table, the one-channel lossy semantics admits every perfect step between the corresponding
configurations, regardless of its designated initial state. -/
theorem unlabelledTr_lossy {s₀ : S} (L : Semantics s₀ δ) {x y : S × List M}
    (h : (lts δ).UnlabelledTr x y) :
    L.lts.UnlabelledTr (x.1, fun _ => x.2) (y.1, fun _ => y.2) := by
  rcases (unlabelledTr_iff δ x y).mp h with
    ⟨m, edge, word⟩ | ⟨m, edge, word⟩ | ⟨edge, word⟩
  · refine ⟨none, (L.step_iff _ _ _).mpr (.inl ⟨(), m, edge, rfl, ?_⟩)⟩
    funext i
    cases i
    simpa using word
  · refine ⟨none, (L.step_iff _ _ _).mpr
      (.inr (.inl ⟨(), m, fun _ => y.2, edge, rfl, ?_, rfl⟩))⟩
    funext i
    cases i
    simpa using word
  · exact ⟨some none, (L.step_iff _ _ _).mpr
      (.inr (.inr (.inr ⟨none, edge, rfl, funext fun _ => word⟩)))⟩

/-- **State reachability in a perfect channel system.** Given finite control states and
messages, a transition table and an initial configuration with any finite word, a target
control state is reachable if zero or more perfect steps lead to it with some final word.

Source: Stephan Spengler, "Reachability and Safety Games under TSO Semantics", GandALF 2024,
EPTCS 409 (2024), doi:10.4204/EPTCS.409.14, arXiv:2411.00847v1, Section 2, Perfect Channel
Systems, p. 156 (not read; unverified). -/
def StateReachable (start : S × List M) (target : S) : Prop :=
  ∃ w, (lts δ).CanReach start (target, w)

/-- **Finite paths.** For finite states and messages, reaching a control state from
`start` is equivalent to reaching some configuration with that state in the reflexive
transitive closure of the unlabelled perfect steps. -/
theorem stateReachable_iff (start : S × List M) (target : S) :
    StateReachable δ start target ↔
      ∃ w, Relation.ReflTransGen (lts δ).UnlabelledTr start (target, w) :=
  exists_congr fun _ => (LTS.reflTransGen_unlabelledTr_iff (lts δ)).symm

/-- **Embedding a finite path.** With the same finite states, messages and table, the
lossy system can reach the target control state from the given perfect start configuration
whenever the perfect system can. The supplied word need not be empty, so the start of
this path need not be the lossy system's designated initial configuration. -/
theorem StateReachable.lossy {s₀ : S} (L : Semantics s₀ δ) {start : S × List M} {target : S}
    (h : StateReachable δ start target) :
    ∃ w, L.lts.CanReach (start.1, fun _ => start.2) (target, fun _ => w) := by
  obtain ⟨w, path⟩ := (stateReachable_iff δ start target).mp h
  refine ⟨w, (LTS.reflTransGen_unlabelledTr_iff L.lts).mp ?_⟩
  exact Relation.ReflTransGen.lift (p := L.lts.UnlabelledTr)
    (fun x : S × List M => (x.1, fun _ => x.2))
    (fun _ _ => unlabelledTr_lossy δ L) _ _ path

end Cslib.Distributed.PerfectChannelSystems
