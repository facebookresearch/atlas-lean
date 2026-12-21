/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.MailboxSynchronizability

/-!
# Tests for the undecidability of mailbox synchronizability

The network with no participant is well formed and synchronizable: each system has exactly one
execution, the empty one. In the network `lonely`, participant `0` sends a message to
participant `1`, which has no transition, and is then final: the message is a mailbox trace, the
synchronous system has no trace at all, so `lonely` is well formed but not synchronizable. In the
network `ping`, participant `1` receives the message: the one-message sequence is the only trace
of either system, so `ping` is well formed and synchronizable. A participant that sends to itself
makes a network ill formed. Finally, a constant predicate on networks is decidable by a
multi-stack machine, so the decision notion that `not_tm2Decidable_synchronizable` rules out is
not empty.
-/

set_option autoImplicit false

open Cslib.Decidability Cslib.Decidability.MailboxSynchronizability

namespace CSLibExtTest.Computability.Distributed.MailboxSynchronizability

/-! ### The network with no participant -/

private theorem mailboxRun_nil {c c' : MailboxConfig} {e : List Action}
    (h : MailboxRun [] c e c') : e = [] := by
  cases h with
  | nil => rfl
  | cons hs _ =>
    cases hs with
    | send _ _ h => simp [automaton] at h
    | receive _ _ _ h _ => simp [automaton] at h

private theorem syncRun_nil {st st' : ℕ → ℕ} {w : List Message}
    (h : SyncRun [] st w st') : w = [] := by
  cases h with
  | nil => rfl
  | cons hs _ =>
    cases hs with
    | mk _ _ h₁ _ => simp [automaton] at h₁

example : WellFormed [] ∧ Synchronizable [] := by
  refine ⟨fun p hp ↦ absurd hp (Nat.not_lt_zero p), ?_⟩
  ext w
  constructor
  · rintro ⟨e, c, hr, -, rfl⟩
    obtain rfl := mailboxRun_nil hr
    exact ⟨_, .nil _, fun p hp ↦ absurd hp (Nat.not_lt_zero p)⟩
  · rintro ⟨st, hr, -⟩
    obtain rfl := syncRun_nil hr
    exact ⟨[], mailboxInit [], .nil _, fun p hp ↦ absurd hp (Nat.not_lt_zero p), rfl⟩

/-! ### A message that nobody receives -/

/-- Participant `0` sends `(0, 1, 0)` and is then in its final state `1`; participant `1` has
no transition, and its initial state `0` is final. -/
private def lonely : Network := [(0, [(0, (true, (0, 1, 0)), 1)], [1]), (0, [], [0])]

private theorem mem_lonely {q s s' : ℕ} {act : Action}
    (h : (s, act, s') ∈ (automaton lonely q).2.1) : act = (true, (0, 1, 0)) := by
  match q, h with
  | 0, h =>
    simp only [lonely, automaton, List.getD_cons_zero, List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  | 1, h => simp [lonely, automaton] at h
  | _ + 2, h => simp [lonely, automaton] at h

private theorem wellFormed_lonely : WellFormed lonely := by
  intro p hp s b m s' h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_lonely h)
  have hp : p < 2 := hp
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · decide
  · simp [lonely, automaton] at h

private theorem mem_mailboxTraces_lonely : [(0, 1, 0)] ∈ mailboxTraces lonely := by
  refine ⟨[(true, (0, 1, 0))], _, .cons (.send _ (0, 1, 0) 1 ?_) (.nil _), ?_, rfl⟩
  · simp [lonely, automaton, mailboxInit]
  · intro p hp
    have hp : p < 2 := hp
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp [lonely, automaton, mailboxInit]

private theorem syncTraces_lonely : syncTraces lonely = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun w ⟨st, h, hf⟩ ↦ ?_
  cases h with
  | nil => simpa [lonely, automaton] using hf 0 (by decide)
  | cons hs _ =>
    cases hs with
    | mk _ _ _ h₂ => simpa using mem_lonely h₂

example : WellFormed lonely ∧ ¬Synchronizable lonely := by
  refine ⟨wellFormed_lonely, fun h ↦ ?_⟩
  have h' : mailboxTraces lonely = syncTraces lonely := h
  have hm := mem_mailboxTraces_lonely
  rw [h', syncTraces_lonely] at hm
  exact hm

/-! ### A message that is received -/

/-- Participant `0` sends `(0, 1, 0)`, participant `1` receives it, and both are then in their
final state `1`. -/
private def ping : Network :=
  [(0, [(0, (true, (0, 1, 0)), 1)], [1]), (0, [(0, (false, (0, 1, 0)), 1)], [1])]

private theorem mem_ping {q s s' : ℕ} {act : Action}
    (h : (s, act, s') ∈ (automaton ping q).2.1) :
    s = 0 ∧ s' = 1 ∧ (q = 0 ∧ act = (true, (0, 1, 0)) ∨ q = 1 ∧ act = (false, (0, 1, 0))) := by
  match q, h with
  | 0, h =>
    simp only [ping, automaton, List.getD_cons_zero, List.mem_singleton, Prod.mk.injEq] at h
    exact ⟨h.1, h.2.2, Or.inl ⟨rfl, h.2.1⟩⟩
  | 1, h =>
    simp only [ping, automaton, List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton,
      Prod.mk.injEq] at h
    exact ⟨h.1, h.2.2, Or.inr ⟨rfl, h.2.1⟩⟩
  | _ + 2, h => simp [ping, automaton] at h

private theorem wellFormed_ping : WellFormed ping := by
  intro p hp s b m s' h
  obtain ⟨-, -, ⟨rfl, hact⟩ | ⟨rfl, hact⟩⟩ := mem_ping h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hact <;> decide

/-- The only execution of the mailbox system of `ping` that ends in final states sends the
message and then receives it. -/
private theorem mailboxTraces_ping : mailboxTraces ping = {[(0, 1, 0)]} := by
  ext w
  constructor
  · rintro ⟨e, c, h, hf, rfl⟩
    cases h with
    | nil => simpa [ping, automaton, mailboxInit] using hf 0 (by decide)
    | cons hs h =>
      cases hs with
      | receive m t₁ rest h₁ hb => simp [mailboxInit] at hb
      | send m t₁ h₁ =>
        obtain ⟨-, rfl, ⟨-, hm⟩ | ⟨-, hm⟩⟩ := mem_ping h₁
        swap
        · simp at hm
        obtain rfl : m = (0, 1, 0) := (Prod.mk.inj hm).2
        cases h with
        | nil => simpa [ping, automaton, mailboxInit] using hf 1 (by decide)
        | cons hs h =>
          cases hs with
          | send m₂ t₂ h₂ =>
            obtain ⟨h0, -, ⟨hq, -⟩ | ⟨-, hm₂⟩⟩ := mem_ping h₂
            · simp [hq] at h0
            · simp at hm₂
          | receive m₂ t₂ rest h₂ hb =>
            obtain ⟨-, rfl, ⟨-, hm₂⟩ | ⟨-, hm₂⟩⟩ := mem_ping h₂
            · simp at hm₂
            obtain rfl : m₂ = (0, 1, 0) := (Prod.mk.inj hm₂).2
            cases h with
            | nil => rfl
            | cons hs h =>
              cases hs with
              | send m₃ t₃ h₃ =>
                obtain ⟨h0, -, ⟨hq, -⟩ | ⟨-, hm₃⟩⟩ := mem_ping h₃
                · simp [hq] at h0
                · simp at hm₃
              | receive m₃ t₃ rest₃ h₃ hb₃ =>
                obtain ⟨h0, -, ⟨-, hm₃⟩ | ⟨hq, -⟩⟩ := mem_ping h₃
                · simp at hm₃
                · simp [hq] at h0
  · rintro rfl
    refine ⟨[(true, (0, 1, 0)), (false, (0, 1, 0))], _,
      .cons (.send _ (0, 1, 0) 1 ?_) (.cons (.receive _ (0, 1, 0) 1 [] ?_ ?_) (.nil _)), ?_, rfl⟩
    · simp [ping, automaton, mailboxInit]
    · simp [ping, automaton, mailboxInit]
    · simp [mailboxInit]
    · intro p hp
      have hp : p < 2 := hp
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp [ping, automaton, mailboxInit]

/-- The only execution of the synchronous system of `ping` that ends in final states exchanges
the message once. -/
private theorem syncTraces_ping : syncTraces ping = {[(0, 1, 0)]} := by
  ext w
  constructor
  · rintro ⟨st, h, hf⟩
    cases h with
    | nil => simpa [ping, automaton] using hf 0 (by decide)
    | cons hs h =>
      cases hs with
      | mk s₁ s₂ h₁ h₂ =>
        obtain ⟨-, rfl, ⟨-, hm⟩ | ⟨-, hm⟩⟩ := mem_ping h₁
        swap
        · simp at hm
        obtain ⟨-, rfl, -⟩ := mem_ping h₂
        obtain rfl := (Prod.mk.inj hm).2
        cases h with
        | nil => rfl
        | cons hs h =>
          cases hs with
          | mk t₁ t₂ g₁ g₂ =>
            obtain ⟨h0, -, ⟨hq, -⟩ | ⟨-, hm₂⟩⟩ := mem_ping g₁
            · simp [hq] at h0
            · simp at hm₂
  · rintro rfl
    refine ⟨_, .cons (.mk _ (0, 1, 0) 1 1 ?_ ?_) (.nil _), ?_⟩
    · simp [ping, automaton]
    · simp [ping, automaton]
    · intro p hp
      have hp : p < 2 := hp
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp [ping, automaton]

example : WellFormed ping ∧ Synchronizable ping :=
  ⟨wellFormed_ping, mailboxTraces_ping.trans syncTraces_ping.symm⟩

/-! ### A message to oneself -/

example : ¬WellFormed [(0, [(0, (true, (0, 0, 0)), 1)], [1])] := fun h ↦
  (h 0 (by decide) 0 true (0, 0, 0) 1 (by simp [automaton])).1 rfl

/-! ### The decision notion -/

/-- A constant predicate on networks is decidable by a multi-stack machine. -/
example : TM2Decidable fun _ : Network ↦ True :=
  tm2Decidable_iff_computablePred.mpr
    ⟨fun _ ↦ instDecidableTrue, (Computable.const true).of_eq fun _ ↦ by simp⟩

example : ¬TM2Decidable fun N : Network ↦ WellFormed N ∧ Synchronizable N :=
  not_tm2Decidable_synchronizable

end CSLibExtTest.Computability.Distributed.MailboxSynchronizability
