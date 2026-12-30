/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.AsyncMessagePassing
public import CSLibExt.Computability.Distributed.FailureDetector
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Asynchronous message passing with crash failures

Crash times are boundaries between protocol events. A process may act before its crash
and still be faulty for the entire execution. Fairness counts every copy already in a
channel to a correct destination, including copies sent by a faulty process.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Distributed.AsyncMessagePassing

open Filter

variable {P Q M : Type*} {G : Digraph P} [DecidableEq P] [DecidableEq M]

/-- A protocol execution with a growing set of crashed processes. The configuration and
crashes at index `n` precede event `n`. An absent event marks the end of a finite execution.
Finiteness of the process set is part of the model, although individual steps require
no enumeration.

Source: [J. Aspnes, *Notes on Theory of Distributed Systems* (arXiv:2001.04235v6,
18 May 2026, Sections 1.1 (p. 3), 2.1–2.2 (pp. 8–10), 9.3 (p. 72, terminology for faulty
processes), 11.3–11.4 (pp. 88–89, fairness) and Chapter 13 (pp. 102–104))][aspnes2026distributed]
(not read; unverified) -/
structure CrashExecution (π : Protocol G Q M) [_finite : Finite P] where
  /-- States and multiset channels before each event. -/
  states : ωSequence (Config P Q M)
  /-- A protocol event or the end of the execution. -/
  events : ℕ → Option (Event P M)
  /-- Processes already crashed by this event boundary. -/
  crashedBy : ℕ → Set P
  /-- A crashed process never recovers. -/
  mono : Monotone crashedBy
  /-- The protocol starts in an initial configuration. -/
  initial : π.IsInitial (states 0)
  /-- Only a live process can act, and the protocol removes exactly the delivered copies. -/
  step : ∀ n e, events n = some e →
    e.proc ∉ crashedBy n ∧ π.lts.Tr (states n) e (states (n + 1))
  /-- After termination there are no further events, configuration changes or crashes. -/
  ended : ∀ n, events n = none → ∀ k ≥ n,
    events k = none ∧ states k = states n ∧ crashedBy k = crashedBy n

namespace CrashExecution

variable [Finite P] {π : Protocol G Q M} (r : CrashExecution π)

/-- Faulty processes are those that crash anywhere in the execution, including those
that took steps earlier.

Source: [J. Aspnes, *Notes on Theory of Distributed Systems* (arXiv:2001.04235v6,
18 May 2026, Sections 1.1 (p. 3), 2.1–2.2 (pp. 8–10), 9.3 (p. 72, terminology for faulty
processes), 11.3–11.4 (pp. 88–89, fairness) and Chapter 13 (pp. 102–104))][aspnes2026distributed]
(not read; unverified) -/
def faulty : Set P := {p | ∃ n, p ∈ r.crashedBy n}

/-- Correct processes are the complement of the execution-wide faulty set.

Source: [J. Aspnes, *Notes on Theory of Distributed Systems* (arXiv:2001.04235v6,
18 May 2026, Sections 1.1 (p. 3), 2.1–2.2 (pp. 8–10), 9.3 (p. 72, terminology for faulty
processes), 11.3–11.4 (pp. 88–89, fairness) and Chapter 13 (pp. 102–104))][aspnes2026distributed]
(not read; unverified) -/
def correct : Set P := r.faultyᶜ

/-- A process takes no step at or after a boundary at which it has crashed. -/
theorem no_step_after_crash {p : P} {n k : ℕ} (hp : p ∈ r.crashedBy n)
    (hn : n ≤ k) {e : Event P M} (he : r.events k = some e) : e.proc ≠ p :=
  fun h ↦ (r.step k e he).1 (h.symm ▸ r.mono hn hp)

/-- The failure-detector model requires a surviving process. When one exists,
the execution's crash sets give a failure pattern. -/
def failurePattern (h : r.correct.Nonempty) : FailureDetector.FailurePattern P where
  crashedBy := r.crashedBy
  mono := r.mono
  exists_correct := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, fun t ht ↦ hp ⟨t, ht⟩⟩

/-- Both execution-wide process sets agree with those of the induced failure pattern. -/
theorem failurePattern_sets (h : r.correct.Nonempty) :
    (r.failurePattern h).crashed = r.faulty ∧ (r.failurePattern h).correct = r.correct := by
  refine ⟨rfl, ?_⟩
  ext p
  exact not_exists.symm

/-- The multiplicity of a message from `i` delivered to `j` in a single event.
An event of any other recipient, or the end of the execution, contributes zero.

Source: [J. Aspnes, *Notes on Theory of Distributed Systems* (arXiv:2001.04235v6,
18 May 2026, Sections 1.1 (p. 3), 2.1–2.2 (pp. 8–10), 9.3 (p. 72, terminology for faulty
processes), 11.3–11.4 (pp. 88–89, fairness) and Chapter 13 (pp. 102–104))][aspnes2026distributed]
(not read; unverified) -/
def deliveredCopies (i j : P) (m : M) : Option (Event P M) → ℕ
  | none => 0
  | some e => if e.proc = j then e.delivered.count (i, m) else 0

/-- A fair execution gives each correct process infinitely many computation events.
For every channel to a correct recipient, all copies present at each boundary are
received by some finite event index. The index may depend on the boundary, channel
and message. The sender may be faulty.

Source: [J. Aspnes, *Notes on Theory of Distributed Systems* (arXiv:2001.04235v6,
18 May 2026, Sections 1.1 (p. 3), 2.1–2.2 (pp. 8–10), 9.3 (p. 72, terminology for faulty
processes), 11.3–11.4 (pp. 88–89, fairness) and Chapter 13 (pp. 102–104))][aspnes2026distributed]
(not read; unverified) -/
def IsFair : Prop :=
  (∀ p ∈ r.correct, ∃ᶠ n in atTop, r.events n = some ⟨p, 0⟩) ∧
    ∀ n i j, j ∈ r.correct → ∀ m, ∃ k ≥ n,
      ((r.states n).chan i j).count m ≤
        ∑ t ∈ Finset.Icc n k, deliveredCopies i j m (r.events t)

/-- For a nonempty population a fair crash-free execution is infinite and satisfies
the protocol's reliable-channel admissibility condition. -/
theorem IsFair.isAdmissible [Nonempty P] {r : CrashExecution π}
    (h : r.IsFair) (hc : r.faulty = ∅) :
    ∃ es : ωSequence (Event P M), (∀ n, r.events n = some (es n)) ∧
      π.IsAdmissible r.states es := by
  have live (p : P) : p ∈ r.correct := by simp [correct, hc]
  have active (n : ℕ) : ∃ e, r.events n = some e := by
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨k, hk, he⟩ := frequently_atTop.mp (h.1 p (live p)) n
    cases hn : r.events n with
    | none =>
      rw [(r.ended n hn k hk).1] at he
      cases he
    | some e => exact ⟨e, rfl⟩
  choose es hes using active
  refine ⟨⟨es⟩, hes, ⟨⟨r.initial, fun n ↦ (r.step n _ (hes n)).2⟩, ?_⟩, ?_⟩
  · intro p
    apply (h.1 p (live p)).mono
    intro n hn
    have e : es n = ⟨p, 0⟩ := Option.some.inj ((hes n).symm.trans hn)
    exact ⟨congrArg Event.proc e, congrArg Event.delivered e⟩
  · intro n i j m hm
    obtain ⟨k, _, hk⟩ := h.2 n i j (live j) m
    have pos := lt_of_lt_of_le (Multiset.count_pos.mpr hm) hk
    obtain ⟨t, ht, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
    rw [hes, deliveredCopies] at hd
    split at hd
    · rename_i he
      exact ⟨t, (Finset.mem_Icc.mp ht).1, he, Multiset.count_ne_zero.mp hd⟩
    · exact (hd rfl).elim

end CrashExecution

end Cslib.Distributed.AsyncMessagePassing
