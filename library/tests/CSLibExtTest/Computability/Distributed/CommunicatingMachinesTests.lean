/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.CommunicatingMachines
import Mathlib.Tactic.FinCases

/-!
# Tests for synchronizability of communicating machines

Below, `p` is the one message of the ping system, and `a` and `c` are the messages `true` (from
peer `0` to peer `1`) and `false` (from peer `1` to peer `0`) of the crossing and swap systems.

* A ping system of two peers: peer `0` sends one message to peer `1`, which receives it. Its
  traces are the empty sequence, `!p` and `!p ?p`, and it is synchronizable, hence language
  synchronizable.
* A crossing system of two peers that each send a message to the other before receiving one. The
  send `!a` alone is a `1`-bounded trace, but no synchronous trace sends `a`, so the system is
  neither language synchronizable nor synchronizable.
* A swap system of two peers that may each send before or after receiving. Every sequence of sent
  messages is that of a synchronous trace, so the system is language synchronizable. The trace
  `!a !c ?a ?c` leaves peer `1` in a state that no synchronous trace sending `a c` reaches, so the
  system is not synchronizable: the two notions differ.
-/

@[expose] public section

namespace Cslib.Distributed.CommunicatingMachines.Tests

open Cslib

/-! ### A synchronizable ping system -/

/-- One message, from peer `0` to peer `1`. -/
def pingMsgs : MessageSet Unit 2 where
  src _ := 0
  dst _ := 1
  src_ne_dst _ := by decide

/-- Each peer moves once, from `false` to `true`: peer `0` by sending, peer `1` by receiving. -/
def pingSys : System.{0, 0} pingMsgs where
  State _ := Bool
  init _ := false
  machine _ := ⟨fun s _ s' => s = false ∧ s' = true⟩

/-- Every run of the ping system from its initial configuration is labelled `ε`, `!p ?p`, or `!p`
with a non-empty channel at its end. -/
theorem ping_run {τ : List (Action Unit)} {γ : pingSys.Config}
    (h : pingSys.lts.MTr pingSys.initConfig τ γ) :
    τ = [] ∨ (τ = [.send ()] ∧ ¬ γ.IsStable) ∨ τ = [.send (), .recv ()] := by
  cases h with
  | refl => exact Or.inl rfl
  | stepL h₁ h₂ =>
    cases h₁ with
    | send a q hq =>
      cases h₂ with
      | refl =>
        refine Or.inr (Or.inl ⟨rfl, fun hst => ?_⟩)
        have := hst 0 1 (by decide)
        simp [pingMsgs, System.initConfig] at this
      | stepL h₃ h₄ =>
        cases h₃ with
        | send b q' hq' =>
          simp [pingSys, pingMsgs, System.initConfig] at hq hq'
          simp_all
        | recv b q' w hq' hw =>
          cases h₄ with
          | refl => exact Or.inr (Or.inr rfl)
          | stepL h₅ h₆ =>
            cases h₅ with
            | send c q'' hq'' =>
              simp [pingSys, pingMsgs, System.initConfig] at hq hq' hq''
              simp_all
            | recv c q'' w' hq'' hw' =>
              simp [pingSys, pingMsgs, System.initConfig] at hq hq' hq''
              simp_all
    | recv a q w hq hw =>
      simp [pingMsgs, System.initConfig] at hw

/-- The run `!p ?p` of the ping system. -/
theorem ping_isTrace_send_recv : pingSys.IsTrace [.send (), .recv ()] := by
  refine ⟨_, .stepL (System.Step.send _ () true ⟨rfl, rfl⟩)
    (.stepL (System.Step.recv _ () true [] ?_ ?_) .refl)⟩
  · simp [pingSys, pingMsgs, System.initConfig]
  · simp [pingMsgs, System.initConfig]

theorem ping_synchronizable : pingSys.Synchronizable := by
  refine Set.Subset.antisymm
    (pingSys.observations_mono (pingSys.boundedTraces_subset_traces 0)) ?_
  have h₀ : ([] : List (Action Unit)) ∈ pingSys.boundedTraces 0 := ⟨⟨_, .refl⟩, [], rfl⟩
  have h₂ : [.send (), .recv ()] ∈ pingSys.boundedTraces 0 := ⟨ping_isTrace_send_recv, [()], rfl⟩
  rintro o (⟨w, ⟨τ, hτ, rfl⟩, rfl⟩ | ⟨τ, hτ, γ, hγ, hst, rfl⟩)
  · obtain ⟨γ, hγ⟩ := pingSys.mem_traces_iff.1 hτ
    rcases ping_run hγ with rfl | ⟨rfl, -⟩ | rfl
    · exact Or.inl ⟨_, ⟨[], h₀, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨_, h₂, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨_, h₂, rfl⟩, rfl⟩
  · rcases ping_run hγ with rfl | ⟨rfl, hns⟩ | rfl
    · exact Or.inr ⟨[], h₀, γ, hγ, hst, rfl⟩
    · exact absurd hst hns
    · exact Or.inr ⟨_, h₂, γ, hγ, hst, rfl⟩

example : pingSys.LanguageSynchronizable :=
  ping_synchronizable.languageSynchronizable

/-! ### A crossing system that is not language synchronizable -/

/-- Two messages: `true` goes from peer `0` to peer `1`, and `false` from peer `1` to peer `0`. -/
def crossMsgs : MessageSet Bool 2 where
  src b := if b then 0 else 1
  dst b := if b then 1 else 0
  src_ne_dst b := by cases b <;> decide

/-- Peer `i` first sends its message, then receives the other peer's message; its state counts
its actions. -/
def crossSys : System.{0, 0} crossMsgs where
  State _ := ℕ
  init _ := 0
  machine i := ⟨fun s x s' => s' = s + 1 ∧
    ((s = 0 ∧ x.1 = .send (decide (i = 0))) ∨ (s = 1 ∧ x.1 = .recv (decide (i = 1))))⟩

theorem cross_send_mem_traces : [Action.send true] ∈ crossSys.traces := by
  refine crossSys.mem_traces_iff.2
    ⟨_, LTS.MTr.single _ (System.Step.send (S := crossSys) _ true (1 : ℕ) ?_)⟩
  simp [crossSys, crossMsgs, System.initConfig]

theorem cross_not_sends_true : [true] ∉ sends '' crossSys.boundedTraces 0 := by
  rintro ⟨τ, ⟨hτ, w, rfl⟩, hw⟩
  rw [sends_flatMap] at hw
  subst hw
  obtain ⟨-, hpeer⟩ := (crossSys.isTrace_iff _).1 hτ
  obtain ⟨s, hs⟩ := hpeer 1
  rw [show List.flatMap (fun a => [Action.send a, Action.recv a]) [true] =
      [Action.send true] ++ [Action.recv true] from rfl, MessageSet.onPeer_append,
    MessageSet.onPeer_singleton, MessageSet.onPeer_singleton] at hs
  have h₀ : crossMsgs.peer (Action.send true) = 1 ↔ False := by decide
  have h₁ : crossMsgs.peer (Action.recv true) = 1 ↔ True := by decide
  rw [dite_eq_right_of_eq_false (propext h₀), dite_eq_left_of_eq_true (propext h₁),
    List.nil_append, LTS.MTr.singleton_iff] at hs
  simp only [crossSys] at hs
  obtain ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ := hs
  · simp at h
  · exact absurd h (by decide)

theorem cross_not_languageSynchronizable : ¬ crossSys.LanguageSynchronizable := by
  intro h
  exact cross_not_sends_true (h ▸ ⟨_, cross_send_mem_traces, rfl⟩)

theorem cross_not_synchronizable : ¬ crossSys.Synchronizable :=
  fun h => cross_not_languageSynchronizable h.languageSynchronizable

/-! ### A swap system that is language synchronizable but not synchronizable -/

/-- Over the messages of the crossing system, peer `i` either sends its message and then receives
the other peer's message (states `0 → 1 → 2`), or receives first and then sends (states
`0 → 3 → 4`). -/
def swapSys : System.{0, 0} crossMsgs where
  State _ := ℕ
  init _ := 0
  machine i := ⟨fun s x s' =>
    (s = 0 ∧ x.1 = .send (decide (i = 0)) ∧ s' = 1) ∨
    (s = 1 ∧ x.1 = .recv (decide (i = 1)) ∧ s' = 2) ∨
    (s = 0 ∧ x.1 = .recv (decide (i = 1)) ∧ s' = 3) ∨
    (s = 3 ∧ x.1 = .send (decide (i = 0)) ∧ s' = 4)⟩

/-- The number of sends made by a peer of the swap system in state `s`: `1` in the states `1`,
`2` and `4`, and `0` otherwise. -/
def swapSent (s : ℕ) : ℕ := if s = 1 ∨ s = 2 ∨ s = 4 then 1 else 0

theorem swapSent_le (s : ℕ) : swapSent s ≤ 1 := by
  unfold swapSent
  split_ifs <;> omega

/-- One step sends the message `b` exactly when it moves the sender of `b` past its send. -/
theorem swap_step_count {γ γ' : swapSys.Config} {x : Action Bool} (h : swapSys.Step γ x γ')
    (b : Bool) : (sends [x]).count b + swapSent (γ.state (crossMsgs.src b)) =
      swapSent (γ'.state (crossMsgs.src b)) := by
  have hp := System.Step.machine_mTr swapSys h (crossMsgs.src b)
  rw [MessageSet.onPeer_singleton] at hp
  split_ifs at hp with hx
  · rw [LTS.MTr.singleton_iff] at hp
    change (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) at hp
    rcases hp with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
      dsimp only at h₂ <;> subst h₂ <;> rw [h₁, h₃] <;> cases b <;> decide
  · have h₀ := hp.nil_eq
    rw [← h₀]
    cases x with
    | send a =>
      have hab : a ≠ b := fun hab => hx (hab ▸ rfl)
      cases a <;> cases b <;> simp_all [sends]
    | recv a => simp [sends]

theorem swap_count {γ γ' : swapSys.Config} {τ : List (Action Bool)}
    (h : swapSys.lts.MTr γ τ γ') (b : Bool) : (sends τ).count b +
      swapSent (γ.state (crossMsgs.src b)) = swapSent (γ'.state (crossMsgs.src b)) := by
  induction h with
  | refl => simp [sends]
  | @stepL γ₁ x γ₂ τ γ₃ hstep _ ih =>
    have h₁ := swap_step_count hstep b
    rw [← List.singleton_append, sends_append, List.count_append]
    omega

/-- A sequence of messages that sends each of the two messages at most once. -/
theorem list_bool_of_count_le {l : List Bool} (ht : l.count true ≤ 1) (hf : l.count false ≤ 1) :
    l = [] ∨ l = [true] ∨ l = [false] ∨ l = [true, false] ∨ l = [false, true] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp
  · cases a <;> simp
  · cases a <;> cases b <;> simp_all
  · cases a <;> cases b <;> cases c <;> simp_all

theorem swap_isTrace_tf : swapSys.IsTrace [.send true, .recv true, .send false, .recv false] := by
  refine ⟨_, .stepL (System.Step.send _ true (1 : ℕ) ?_) (.stepL (System.Step.recv _ true
    (3 : ℕ) [] ?_ ?_) (.stepL (System.Step.send _ false (4 : ℕ) ?_) (.stepL (System.Step.recv _
    false (2 : ℕ) [] ?_ ?_) .refl)))⟩ <;>
    simp [swapSys, crossMsgs, System.initConfig, Function.update]

theorem swap_isTrace_ft : swapSys.IsTrace [.send false, .recv false, .send true, .recv true] := by
  refine ⟨_, .stepL (System.Step.send _ false (1 : ℕ) ?_) (.stepL (System.Step.recv _ false
    (3 : ℕ) [] ?_ ?_) (.stepL (System.Step.send _ true (4 : ℕ) ?_) (.stepL (System.Step.recv _
    true (2 : ℕ) [] ?_ ?_) .refl)))⟩ <;>
    simp [swapSys, crossMsgs, System.initConfig, Function.update]

theorem swap_languageSynchronizable : swapSys.LanguageSynchronizable := by
  refine Set.Subset.antisymm (Set.image_mono (swapSys.boundedTraces_subset_traces 0)) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  obtain ⟨γ, hγ⟩ := swapSys.mem_traces_iff.1 hτ
  have hc : ∀ b, (sends τ).count b ≤ 1 := fun b => by
    have h₁ := swap_count hγ b
    have h₂ := swapSent_le (γ.state (crossMsgs.src b))
    have h₀ : swapSent (swapSys.initConfig.state (crossMsgs.src b)) = 0 := rfl
    omega
  obtain ⟨γtf, htf⟩ := swap_isTrace_tf
  obtain ⟨γft, hft⟩ := swap_isTrace_ft
  obtain ⟨γt, ht, -⟩ := LTS.MTr.split (μs := [Action.send true, Action.recv true]) htf
  obtain ⟨γf, hf, -⟩ := LTS.MTr.split (μs := [Action.send false, Action.recv false]) hft
  rcases list_bool_of_count_le (hc true) (hc false) with h | h | h | h | h <;> rw [h]
  · exact ⟨[], ⟨⟨_, .refl⟩, [], rfl⟩, rfl⟩
  · exact ⟨_, ⟨⟨_, ht⟩, [true], rfl⟩, rfl⟩
  · exact ⟨_, ⟨⟨_, hf⟩, [false], rfl⟩, rfl⟩
  · exact ⟨_, ⟨⟨_, htf⟩, [true, false], rfl⟩, rfl⟩
  · exact ⟨_, ⟨⟨_, hft⟩, [false, true], rfl⟩, rfl⟩

/-- Peer `1` ends in state `4` after `!a ?a !c ?c`, and in state `2` after `!a !c ?a ?c`, where
`a` is the message `true` and `c` the message `false`. -/
theorem swap_peer_one_state {τ : List (Action Bool)} {γ : swapSys.Config}
    (h : swapSys.lts.MTr swapSys.initConfig τ γ) :
    (τ = [.send true, .recv true, .send false, .recv false] → @Eq ℕ (γ.state 1) 4) ∧
      (τ = [.send true, .send false, .recv true, .recv false] → @Eq ℕ (γ.state 1) 2) := by
  have hp := swapSys.machine_mTr_of_mTr h 1
  constructor <;> rintro rfl
  · change (swapSys.machine 1).MTr (swapSys.init 1) [⟨.recv true, rfl⟩, ⟨.send false, rfl⟩]
      (γ.state 1) at hp
    rcases hp with _ | ⟨h₁, _ | ⟨h₂, hp⟩⟩
    cases hp
    simp [swapSys] at h₁ h₂
    omega
  · change (swapSys.machine 1).MTr (swapSys.init 1) [⟨.send false, rfl⟩, ⟨.recv true, rfl⟩]
      (γ.state 1) at hp
    rcases hp with _ | ⟨h₁, _ | ⟨h₂, hp⟩⟩
    cases hp
    simp [swapSys] at h₁ h₂
    omega

theorem swap_not_synchronizable : ¬ swapSys.Synchronizable := by
  intro h
  obtain ⟨γ, hγ⟩ : swapSys.IsTrace [.send true, .send false, .recv true, .recv false] := by
    refine ⟨_, .stepL (System.Step.send _ true (1 : ℕ) ?_) (.stepL (System.Step.send _ false
      (1 : ℕ) ?_) (.stepL (System.Step.recv _ true (2 : ℕ) [] ?_ ?_) (.stepL (System.Step.recv _
      false (2 : ℕ) [] ?_ ?_) .refl)))⟩ <;>
      simp [swapSys, crossMsgs, System.initConfig, Function.update]
  have hst : γ.IsStable := by
    intro i j hij
    have h₁ := swapSys.chan_append_of_mTr hγ i j hij
    revert hij h₁
    fin_cases i <;> fin_cases j <;> simp [System.initConfig, MessageSet.sentOn,
      MessageSet.recvOn, crossMsgs]
  have hmem : Sum.inr ([true, false], γ) ∈ swapSys.observations swapSys.traces :=
    Or.inr ⟨_, swapSys.mem_traces_iff.2 ⟨γ, hγ⟩, γ, hγ, hst, rfl⟩
  rw [← h] at hmem
  rcases hmem with ⟨_, _, hc⟩ | ⟨τ, ⟨-, w, rfl⟩, γ', hγ', -, he⟩
  · exact Sum.inl_ne_inr hc
  · simp only [Sum.inr.injEq, Prod.mk.injEq, sends_flatMap] at he
    obtain ⟨rfl, rfl⟩ := he
    have h₄ := (swap_peer_one_state hγ').1 rfl
    have h₂ := (swap_peer_one_state hγ).2 rfl
    omega

end Cslib.Distributed.CommunicatingMachines.Tests
