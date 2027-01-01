/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
import CSLibExt.Computability.Decidability.PCPBinary
import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Generalized synchronizability of mailbox systems is undecidable

A network of communicating finite automata is synchronizable for mailbox communication when its
accepting executions send the same sequences of messages whether each participant reads all its
messages, whoever sent them, from one FIFO mailbox, or each message is received at the moment it
is sent. Once the automata may have arbitrary accepting states, no algorithm decides this
property ([C. Di Giusto, L. Laversa and K. Peters, *Synchronisability in Mailbox Communication*
(Theorem 3.5)][digiusto2024synchronisability]).

Networks are concrete data, so that a multi-stack machine can read them. The participants of a
list of `n` automata are `0, …, n - 1`. A message is a triple `(p, q, a)` of naturals, its
sender `p`, its receiver `q` and its payload `a`. An action `(b, m)` is the send of `m` by its
sender when `b = true` and the receive of `m` by its receiver when `b = false`. An automaton is a
triple `(s₀, δ, F)` made of an initial state, a list of transitions `(s, act, s')` and a list of
final states, all states being naturals. The messages of a network are the ones its transitions
use. A network is well formed when every transition of participant `p` is a send by `p` or a
receive by `p` of a message whose sender and receiver are two different participants of the
network.

## Proof

The Post correspondence problem over `Bool`, which is undecidable (`not_tm2Decidable_pcp_bool`),
many-one reduces to the complement of the problem. An instance `P` goes to a well-formed network
of five participants, built on the idea of the paper's encoding (Section 3) with another layout:

* the guesser `0` picks dominoes of `P`, at least one. For each it first sends a message to
  participant `4`, which has no transition, then the letters of the domino's top word to the
  relay `1` and those of its bottom word to the relay `2`. It ends by sending an end marker to
  each relay, which takes it to its only final state;
* each relay passes the letters it receives on to the checker `3`, then the end marker;
* the checker takes a letter from relay `1` and the same letter from relay `2`, as many times as
  it likes, then the end marker of relay `1` and that of relay `2`, and only then is final.

In the synchronous system the guesser never moves, since nobody receives the messages to `4`, so
no execution reaches a final configuration and there are no traces. In the mailbox system an
execution that ends with every participant in a final state exists exactly when `P` has a
solution. Given a solution, the guesser makes all its sends first, and then the relays and the
checker move in turn. Conversely, along such an execution the actions of each participant follow
a path of its automaton, and each mailbox hands out, in order, a prefix of the messages sent to
it; so the checker reads the top word and the bottom word of the guessed dominoes and finds them
equal. Hence the network is synchronizable exactly when `P` has no solution.

These two facts play the parts of Lemmas 3.3 and 3.4 of the paper. The paper's network has four
participants: its guesser sends indices, two automata write out the corresponding words, and the
checker ends by sending a message that nobody receives.

## Main results

- `not_tm2Decidable_synchronizable`: no multi-stack machine decides whether a network is well
  formed and synchronizable.

## References

* [C. Di Giusto, L. Laversa and K. Peters, *Synchronisability in Mailbox Communication*
  (Section 2, Section 3, Lemmas 3.3 and 3.4, Theorem 3.5)][digiusto2024synchronisability]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.MailboxSynchronizability

/-- A message `(p, q, a)`: sender `p`, receiver `q` and content `a`, all natural numbers. -/
abbrev Message := ℕ × ℕ × ℕ

/-- An action `(b, m)`: the send `p!q a` of `m = (p, q, a)` if `b = true`, the receive
`q?p a` of `m` if `b = false`. -/
abbrev Action := Bool × Message

/-- A transition `(s, act, s')` from state `s` to state `s'` labeled by `act`; states are
natural numbers. -/
abbrev Transition := ℕ × Action × ℕ

/-- A finite automaton `(s₀, δ, F)`: initial state, transitions and final states. -/
abbrev Automaton := ℕ × List Transition × List ℕ

/-- A network of communicating automata: the participants of a network of `n` automata are
`0, …, n - 1`, and participant `p` runs the automaton at index `p`. -/
abbrev Network := List Automaton

/-- **Automaton of a participant.** The automaton of participant `p` (the empty automaton for
`p` outside the network). -/
def automaton (N : Network) (p : ℕ) : Automaton := N.getD p (0, [], [])

/-- Well-formed networks (Section 2 and Definition 2.1): every transition of participant `p` is a
send by `p` or a receive by `p` of a message whose sender and receiver are distinct
participants. -/
def WellFormed (N : Network) : Prop :=
  ∀ p < N.length, ∀ (s : ℕ) (b : Bool) (m : Message) (s' : ℕ),
    (s, (b, m), s') ∈ (automaton N p).2.1 →
      m.1 ≠ m.2.1 ∧ m.1 < N.length ∧ m.2.1 < N.length ∧
        (b = true → m.1 = p) ∧ (b = false → m.2.1 = p)

/-- A configuration of the mailbox system: the state of each participant and the content of
its FIFO mailbox. -/
structure MailboxConfig where
  /-- The current state of each participant. -/
  state : ℕ → ℕ
  /-- The mailbox of each participant, head first. -/
  buffer : ℕ → List Message

/-- One step of the mailbox system. A send of `m = (p, q, a)` moves `p` along a matching
transition and appends `m` to the mailbox of `q`, whoever the sender; a receive of `m` moves `q`
along a matching transition and needs `m` at the head of the mailbox of `q`, which it removes. -/
inductive MailboxStep (N : Network) : MailboxConfig → Action → MailboxConfig → Prop
  | send (c : MailboxConfig) (m : Message) (s' : ℕ)
      (h : (c.state m.1, (true, m), s') ∈ (automaton N m.1).2.1) :
      MailboxStep N c (true, m)
        ⟨Function.update c.state m.1 s',
          Function.update c.buffer m.2.1 (c.buffer m.2.1 ++ [m])⟩
  | receive (c : MailboxConfig) (m : Message) (s' : ℕ) (rest : List Message)
      (h : (c.state m.2.1, (false, m), s') ∈ (automaton N m.2.1).2.1)
      (hb : c.buffer m.2.1 = m :: rest) :
      MailboxStep N c (false, m)
        ⟨Function.update c.state m.2.1 s', Function.update c.buffer m.2.1 rest⟩

/-- A run of the mailbox system from `c` to `c'` performing the actions `e`. -/
inductive MailboxRun (N : Network) : MailboxConfig → List Action → MailboxConfig → Prop
  | nil (c : MailboxConfig) : MailboxRun N c [] c
  | cons {c c' c'' : MailboxConfig} {act : Action} {e : List Action} :
      MailboxStep N c act c' → MailboxRun N c' e c'' → MailboxRun N c (act :: e) c''

/-- The initial configuration: every participant in its initial state, every mailbox empty. -/
def mailboxInit (N : Network) : MailboxConfig := ⟨fun p ↦ (automaton N p).1, fun _ ↦ []⟩

/-- The states `st` are final when every participant is in one of its final states. -/
def IsFinal (N : Network) (st : ℕ → ℕ) : Prop := ∀ p < N.length, st p ∈ (automaton N p).2.2

/-- The send actions of a sequence of actions, as the list of messages sent. -/
def sends (e : List Action) : List Message :=
  e.filterMap fun act ↦ if act.1 then some act.2 else none

/-- The traces of the mailbox system: the projections on send actions of its executions, the
action sequences from the initial configuration to a final one (mailbox contents arbitrary). -/
def mailboxTraces (N : Network) : Set (List Message) :=
  {w | ∃ (e : List Action) (c : MailboxConfig),
    MailboxRun N (mailboxInit N) e c ∧ IsFinal N c.state ∧ sends e = w}

/-- One step of the synchronous system: the send of `m = (p, q, a)` by `p` and its receive by
`q` happen together, both participants moving along matching transitions. -/
inductive SyncStep (N : Network) : (ℕ → ℕ) → Message → (ℕ → ℕ) → Prop
  | mk (st : ℕ → ℕ) (m : Message) (s₁ s₂ : ℕ)
      (h₁ : (st m.1, (true, m), s₁) ∈ (automaton N m.1).2.1)
      (h₂ : (st m.2.1, (false, m), s₂) ∈ (automaton N m.2.1).2.1) :
      SyncStep N st m (Function.update (Function.update st m.1 s₁) m.2.1 s₂)

/-- A run of the synchronous system from the states `st` to `st'` exchanging the messages `w`,
one synchronous send-receive step per message. -/
inductive SyncRun (N : Network) : (ℕ → ℕ) → List Message → (ℕ → ℕ) → Prop
  | nil (st : ℕ → ℕ) : SyncRun N st [] st
  | cons {st st' st'' : ℕ → ℕ} {m : Message} {w : List Message} :
      SyncStep N st m st' → SyncRun N st' w st'' → SyncRun N st (m :: w) st''

/-- The traces of the synchronous system: the sequences of messages sent along its executions
from the initial states to final states. -/
def syncTraces (N : Network) : Set (List Message) :=
  {w | ∃ st : ℕ → ℕ, SyncRun N (fun p ↦ (automaton N p).1) w st ∧ IsFinal N st}

/-- Synchronizability (Definition 2.9): the mailbox system and the synchronous system have the
same traces. -/
def Synchronizable (N : Network) : Prop := mailboxTraces N = syncTraces N

/-! ### Paths of an automaton and what a run shows of each participant -/

/-- The transitions `δ` as a labeled transition system; its multistep transitions
`(autLTS δ).MTr s e s'` are the paths of `δ` from `s` to `s'` labeled by `e`. -/
private abbrev autLTS (δ : List Transition) : LTS ℕ Action := ⟨fun s act s' ↦ (s, act, s') ∈ δ⟩

/-- The participant performing an action: the sender of a send, the receiver of a receive. -/
private def actor (act : Action) : ℕ := cond act.1 act.2.1 act.2.2.1

/-- The actions of `e` performed by `p`. -/
private def proj (p : ℕ) (e : List Action) : List Action := e.filter fun act ↦ actor act = p

/-- The messages sent to `q` along `e`, in order. -/
private def sentTo (q : ℕ) (e : List Action) : List Message :=
  e.filterMap fun act ↦ if act.1 = true ∧ act.2.2.1 = q then some act.2 else none

/-- The messages received by `q` along `e`, in order. -/
private def recvdBy (q : ℕ) (e : List Action) : List Message :=
  e.filterMap fun act ↦ if act.1 = false ∧ act.2.2.1 = q then some act.2 else none

@[simp] private theorem sentTo_nil (q : ℕ) : sentTo q [] = [] := rfl

@[simp] private theorem sentTo_cons_send (q : ℕ) (m : Message) (e : List Action) :
    sentTo q ((true, m) :: e) = if m.2.1 = q then m :: sentTo q e else sentTo q e := by
  by_cases h : m.2.1 = q <;> simp [sentTo, h]

@[simp] private theorem sentTo_cons_recv (q : ℕ) (m : Message) (e : List Action) :
    sentTo q ((false, m) :: e) = sentTo q e := by
  simp [sentTo]

@[simp] private theorem sentTo_append (q : ℕ) (e e' : List Action) :
    sentTo q (e ++ e') = sentTo q e ++ sentTo q e' :=
  List.filterMap_append

@[simp] private theorem recvdBy_nil (q : ℕ) : recvdBy q [] = [] := rfl

@[simp] private theorem recvdBy_cons_send (q : ℕ) (m : Message) (e : List Action) :
    recvdBy q ((true, m) :: e) = recvdBy q e := by
  simp [recvdBy]

@[simp] private theorem recvdBy_cons_recv (q : ℕ) (m : Message) (e : List Action) :
    recvdBy q ((false, m) :: e) = if m.2.1 = q then m :: recvdBy q e else recvdBy q e := by
  by_cases h : m.2.1 = q <;> simp [recvdBy, h]

@[simp] private theorem proj_nil (p : ℕ) : proj p [] = [] := rfl

@[simp] private theorem proj_cons_send (p : ℕ) (m : Message) (e : List Action) :
    proj p ((true, m) :: e) = if m.1 = p then (true, m) :: proj p e else proj p e := by
  by_cases h : m.1 = p <;> simp [proj, actor, h]

@[simp] private theorem proj_cons_recv (p : ℕ) (m : Message) (e : List Action) :
    proj p ((false, m) :: e) = if m.2.1 = p then (false, m) :: proj p e else proj p e := by
  by_cases h : m.2.1 = p <;> simp [proj, actor, h]

/-- Receives by `q` are actions of `q`. -/
private theorem recvdBy_proj (q : ℕ) (e : List Action) : recvdBy q (proj q e) = recvdBy q e := by
  induction e with
  | nil => rfl
  | cons act e ih =>
    obtain ⟨b, m⟩ := act
    cases b
    · by_cases h : m.2.1 = q <;> simp [h, ih]
    · by_cases h : m.1 = q <;> simp [h, ih]

/-- Sends by `p` are the sends whose sender is `p`. -/
private theorem sentTo_proj (q p : ℕ) (e : List Action) :
    sentTo q (proj p e) = (sentTo q e).filter fun m ↦ m.1 = p := by
  induction e with
  | nil => rfl
  | cons act e ih =>
    obtain ⟨b, m⟩ := act
    cases b
    · by_cases h : m.2.1 = p <;> simp [h, ih]
    · by_cases h : m.1 = p <;> by_cases h' : m.2.1 = q <;> simp [h, h', ih]

private theorem sentTo_proj_of {q p : ℕ} {e : List Action}
    (h : ∀ act ∈ e, act.1 = true → act.2.2.1 = q → act.2.1 = p) :
    sentTo q (proj p e) = sentTo q e := by
  rw [sentTo_proj, List.filter_eq_self]
  intro m hm
  simp only [sentTo, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hm
  obtain ⟨act, hact, ⟨h1, h2⟩, rfl⟩ := hm
  simpa using h act hact h1 h2

/-- Every action of a run is the label of a transition of the participant performing it. -/
private theorem run_label {N : Network} {c c' : MailboxConfig} {e : List Action}
    (h : MailboxRun N c e c') :
    ∀ act ∈ e, ∃ s s', (s, act, s') ∈ (automaton N (actor act)).2.1 := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    intro act hact
    rcases List.mem_cons.mp hact with rfl | hact
    · cases hs with
      | send m s' h => exact ⟨_, _, h⟩
      | receive m s' rest h hb => exact ⟨_, _, h⟩
    · exact ih act hact

/-- The actions of participant `p` in a run form a path of its automaton. -/
private theorem run_proj {N : Network} {c c' : MailboxConfig} {e : List Action}
    (h : MailboxRun N c e c') (p : ℕ) :
    (autLTS (automaton N p).2.1).MTr (c.state p) (proj p e) (c'.state p) := by
  induction h with
  | nil c => exact .refl
  | cons hs _ ih =>
    cases hs with
    | send m s' h =>
      by_cases hp : m.1 = p
      · subst hp
        simp only [proj_cons_send, ↓reduceIte]
        exact .stepL h (by simpa using ih)
      · simp only [proj_cons_send, hp, ↓reduceIte]
        simpa [Function.update_of_ne (Ne.symm hp)] using ih
    | receive m s' rest h hb =>
      by_cases hp : m.2.1 = p
      · subst hp
        simp only [proj_cons_recv, ↓reduceIte]
        exact .stepL h (by simpa using ih)
      · simp only [proj_cons_recv, hp, ↓reduceIte]
        simpa [Function.update_of_ne (Ne.symm hp)] using ih

/-- The mailbox of `q` is FIFO: what it held and was sent equals what it delivered and holds. -/
private theorem run_buffer {N : Network} {c c' : MailboxConfig} {e : List Action}
    (h : MailboxRun N c e c') (q : ℕ) :
    c.buffer q ++ sentTo q e = recvdBy q e ++ c'.buffer q := by
  induction h with
  | nil c => simp
  | cons hs _ ih =>
    cases hs <;> grind [sentTo_cons_send, sentTo_cons_recv, recvdBy_cons_send, recvdBy_cons_recv]

/-! ### Building runs -/

/-- `c'` is reachable from `c` in the mailbox system. -/
private def Reach (N : Network) (c c' : MailboxConfig) : Prop := ∃ e, MailboxRun N c e c'

private theorem run_append {N : Network} {c c' c'' : MailboxConfig} {e e' : List Action}
    (h : MailboxRun N c e c') (h' : MailboxRun N c' e' c'') : MailboxRun N c (e ++ e') c'' := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

private theorem Reach.trans {N : Network} {c c' c'' : MailboxConfig} (h : Reach N c c')
    (h' : Reach N c' c'') : Reach N c c'' :=
  let ⟨_, he⟩ := h
  let ⟨_, he'⟩ := h'
  ⟨_, run_append he he'⟩

/-- A participant can follow a path of its automaton on its own, provided its mailbox starts
with the messages the path receives and the path sends nothing to itself. -/
private theorem reach_of_path {N : Network} {p σ σ' : ℕ} {a : List Action}
    (h : (autLTS (automaton N p).2.1).MTr σ a σ') (ha : ∀ x ∈ a, actor x = p)
    (hself : ∀ x ∈ a, x.1 = true → x.2.2.1 ≠ p) (R : List Message) :
    ∀ c : MailboxConfig, c.state p = σ → c.buffer p = recvdBy p a ++ R →
      ∃ c', Reach N c c' ∧ c'.state = Function.update c.state p σ' ∧
        c'.buffer = Function.update (fun q ↦ c.buffer q ++ sentTo q a) p R := by
  induction h with
  | @refl s =>
    intro c hs hb
    refine ⟨c, ⟨[], .nil c⟩, ?_, ?_⟩ <;> simp_all
  | @stepL s act s₁ e s₂ ht _ ih =>
    intro c hs hb
    obtain ⟨c₁, hc₁, hst, hbuf⟩ : ∃ c₁, MailboxStep N c act c₁ ∧
        c₁.state = Function.update c.state p s₁ ∧
        c₁.buffer = Function.update (fun q ↦ c.buffer q ++ sentTo q [act]) p
          (recvdBy p e ++ R) := by
      obtain ⟨b, m⟩ := act
      have hact := ha (b, m) List.mem_cons_self
      cases b
      · obtain rfl : m.2.1 = p := hact
        exact ⟨_, .receive c m s₁ _ (hs ▸ ht) (by simpa using hb), rfl, by simp⟩
      · obtain rfl : m.1 = p := hact
        have hne : m.2.1 ≠ m.1 := hself (true, m) List.mem_cons_self rfl
        exact ⟨_, .send c m s₁ (hs ▸ ht), rfl, by
          funext q; grind [sentTo_cons_send, sentTo_nil, recvdBy_cons_send]⟩
    obtain ⟨c', hr, hs', hb'⟩ := ih (fun x hx ↦ ha x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hself x (List.mem_cons_of_mem _ hx)) c₁ (by simp [hst]) (by simp [hbuf])
    refine ⟨c', Reach.trans ⟨_, .cons hc₁ (.nil _)⟩ hr, by simp [hs', hst], ?_⟩
    have hsent : ∀ q, sentTo q (act :: e) = sentTo q [act] ++ sentTo q e :=
      (sentTo_append · [act] e)
    funext q
    by_cases hq : q = p <;> simp [hb', hbuf, hsent, hq]

/-! ### The network of a PCP instance -/

/-- The state of the guesser that still has to perform the sends `w`. -/
private def code (w : List Action) : ℕ := Encodable.encode w + 3

private theorem code_injective : Function.Injective code := fun _ _ h ↦
  Encodable.encode_injective (Nat.add_right_cancel h)

/-- Transitions performing the sends `w` one by one, from `code w` to `code []`. -/
private def chain : List Action → List Transition
  | [] => []
  | x :: w => (code (x :: w), x, code w) :: chain w

/-- The sends of a domino: its top letters to participant `1`, then its bottom letters
to participant `2`. -/
private def acts (d : Post.Domino Bool) : List Action :=
  d.1.map (fun b ↦ (true, (0, 1, b.toNat))) ++ d.2.map (fun b ↦ (true, (0, 2, b.toNat)))

/-- The guess of a domino: a message to participant `4`, which never receives. -/
private def guess : Action := (true, (0, 4, 0))

/-- The guesser: from `0`, then from `code []` again and again, it guesses a domino of `P` and
sends its letters; from `code []` it may instead send the two end markers. -/
private def transI (P : List (Post.Domino Bool)) : List Transition :=
  P.flatMap (fun d ↦ (0, guess, code (acts d)) :: (code [], guess, code (acts d)) ::
    chain (acts d)) ++ [(code [], (true, (0, 1, 2)), 1), (1, (true, (0, 2, 2)), 2)]

/-- For any action families `r, w`, three paths from state `0` have labels `[r a, w a]`:
the bits `a = 0, 1` loop back to `0` via `3, 4` respectively, and the end marker `a = 2`
leads via `2` to state `1`. -/
private def letters (r w : ℕ → Action) : List Transition :=
  [(0, r 0, 3), (3, w 0, 0), (0, r 1, 4), (4, w 1, 0), (0, r 2, 2), (2, w 2, 1)]

/-- The relay `p`: forwards to the checker `3` the letters it receives from the guesser, then
the end marker `2`. -/
private def transW (p : ℕ) : List Transition :=
  letters (fun a ↦ (false, (0, p, a))) fun a ↦ (true, (p, 3, a))

/-- The checker: receives a letter from relay `1`, the same letter from relay `2`, and so on,
until both end markers. -/
private def transL : List Transition :=
  letters (fun a ↦ (false, (1, 3, a))) fun a ↦ (false, (2, 3, a))

/-- The network of a PCP instance `P`: the guesser, the two relays, the checker and a
participant that never receives. -/
private def net (P : List (Post.Domino Bool)) : Network :=
  [(0, transI P, [2]), (0, transW 1, [1]), (0, transW 2, [1]), (0, transL, [1]), (0, [], [0])]

@[simp] private theorem automaton_net_zero (P : List (Post.Domino Bool)) :
    automaton (net P) 0 = (0, transI P, [2]) := rfl

@[simp] private theorem automaton_net_one (P : List (Post.Domino Bool)) :
    automaton (net P) 1 = (0, transW 1, [1]) := rfl

@[simp] private theorem automaton_net_two (P : List (Post.Domino Bool)) :
    automaton (net P) 2 = (0, transW 2, [1]) := rfl

@[simp] private theorem automaton_net_three (P : List (Post.Domino Bool)) :
    automaton (net P) 3 = (0, transL, [1]) := rfl

@[simp] private theorem automaton_net_four (P : List (Post.Domino Bool)) :
    automaton (net P) 4 = (0, [], [0]) := rfl

private theorem automaton_net_of_le (P : List (Post.Domino Bool)) {p : ℕ} (hp : 5 ≤ p) :
    automaton (net P) p = (0, [], []) :=
  List.getD_eq_default _ _ (by simpa [net] using hp)

@[simp] private theorem length_net (P : List (Post.Domino Bool)) : (net P).length = 5 := rfl

private theorem init_state_net (P : List (Post.Domino Bool)) (p : ℕ) :
    (automaton (net P) p).1 = 0 := by
  rcases (by omega : p ≤ 4 ∨ 5 ≤ p) with hp | hp
  · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [automaton_net_of_le P hp]

private theorem mem_chain {s s' : ℕ} {act : Action} :
    ∀ {w : List Action}, (s, act, s') ∈ chain w → act ∈ w ∧ ∃ w', s = code (act :: w') ∧
      s' = code w'
  | [], h => by simp [chain] at h
  | x :: w, h => by
    simp only [chain, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, w, rfl, rfl⟩
    · obtain ⟨h₁, w', h₂⟩ := mem_chain h
      exact ⟨List.mem_cons_of_mem _ h₁, w', h₂⟩

private theorem mem_acts {act : Action} {d : Post.Domino Bool} (h : act ∈ acts d) :
    act.1 = true ∧ act.2.1 = 0 ∧ (act.2.2.1 = 1 ∨ act.2.2.1 = 2) := by
  simp only [acts, List.mem_append, List.mem_map] at h
  rcases h with ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩ <;> simp

private theorem mem_transI {P : List (Post.Domino Bool)} {s s' : ℕ} {act : Action}
    (h : (s, act, s') ∈ transI P) :
    (∃ d ∈ P, act = guess ∧ s' = code (acts d) ∧ (s = 0 ∨ s = code [])) ∨
    (∃ w, s = code (act :: w) ∧ s' = code w ∧ act.1 = true ∧ act.2.1 = 0 ∧
      (act.2.2.1 = 1 ∨ act.2.2.1 = 2)) ∨
    (s = code [] ∧ act = (true, (0, 1, 2)) ∧ s' = 1) ∨
    (s = 1 ∧ act = (true, (0, 2, 2)) ∧ s' = 2) := by
  simp only [transI, List.mem_append, List.mem_flatMap, List.mem_cons, Prod.mk.injEq,
    List.mem_nil_iff, or_false] at h
  rcases h with ⟨d, hd, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    <;> grind [mem_chain, mem_acts]

/-! ### Well-formedness and the synchronous system -/

private theorem wellFormed_net (P : List (Post.Domino Bool)) : WellFormed (net P) := by
  intro p hp s b m s' h
  rw [length_net] at hp ⊢
  rcases (by omega : p = 4 ∨ p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl | rfl
  · simp at h
  · rcases mem_transI h with ⟨d, -, h, -⟩ | ⟨w, -, -, h₁, h₂, h₃⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
      grind [guess]
  all_goals
    simp only [automaton_net_one, automaton_net_two, automaton_net_three, transW, transL, letters,
      List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    grind

/-- In the synchronous system the guesser never moves: its first move sends to `4`, which has
no transition. -/
private theorem syncRun_net {P : List (Post.Domino Bool)} {st st' : ℕ → ℕ} {w : List Message}
    (h : SyncRun (net P) st w st') (h0 : st 0 = 0) : st' 0 = 0 := by
  induction h with
  | nil => exact h0
  | @cons st₁ st₂ st₃ m w hs _ ih =>
    apply ih
    cases hs with
    | mk s₁ s₂ h₁ h₂ =>
      by_cases hr : m.2.1 = 0
      · rw [hr, automaton_net_zero] at h₂
        rcases mem_transI h₂ with ⟨d, -, h, -⟩ | ⟨w, -, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
          simp [guess] at h
      · by_cases hs : m.1 = 0
        · rw [hs, h0, automaton_net_zero] at h₁
          rcases mem_transI h₁ with ⟨d, -, h, -, -⟩ | ⟨w, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · simp only [guess, Prod.mk.injEq, true_and] at h
            subst h
            simp at h₂
          · simp [code] at h
          · simp [code] at h
          · simp at h
        · rw [Function.update_of_ne (Ne.symm hr), Function.update_of_ne (Ne.symm hs), h0]

private theorem syncTraces_net (P : List (Post.Domino Bool)) : syncTraces (net P) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun w ⟨st, h, hf⟩ ↦ ?_
  have h0 := syncRun_net h (init_state_net P 0)
  have := hf 0 (by simp)
  simp [h0] at this

/-! ### A final mailbox run gives a PCP solution -/

/-- The sends of the guesser for the guessed dominoes `s`, end markers excluded. -/
private def word (s : List (Post.Domino Bool)) : List Action := s.flatMap fun d ↦ guess :: acts d

/-- The two end markers of the guesser. -/
private def endActs : List Action := [(true, (0, 1, 2)), (true, (0, 2, 2))]

private theorem word_cons (d : Post.Domino Bool) (s : List (Post.Domino Bool)) :
    word (d :: s) = guess :: (acts d ++ word s) :=
  List.flatMap_cons

private theorem path_transI {P : List (Post.Domino Bool)} {σ σ' : ℕ} {a : List Action}
    (h : (autLTS (transI P)).MTr σ a σ') (h2 : σ' = 2) :
    (σ = 0 → ∃ s, s ≠ [] ∧ (∀ d ∈ s, d ∈ P) ∧ a = word s ++ endActs) ∧
    (∀ w, σ = code w → ∃ s, (∀ d ∈ s, d ∈ P) ∧ a = w ++ word s ++ endActs) ∧
    (σ = 1 → a = [(true, (0, 2, 2))]) ∧ (σ = 2 → a = []) := by
  have hc : ∀ w, 3 ≤ code w := fun w ↦ Nat.le_add_left 3 _
  induction h with
  | refl => grind
  | stepL ht _ ih =>
    obtain ⟨-, ihc, ih1, ih2⟩ := ih h2
    rcases mem_transI ht with ⟨d, hd, rfl, rfl, hstart⟩ | ⟨w, rfl, rfl, -⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨s, hsP, rfl⟩ := ihc (acts d) rfl
      have hs : ∀ d' ∈ d :: s, d' ∈ P := by simpa [hd] using hsP
      refine ⟨fun _ ↦ ⟨d :: s, by simp, hs, by simp [word_cons]⟩, fun w hw ↦ ?_, by grind⟩
      have hw' : w = [] := code_injective (by grind)
      exact ⟨d :: s, hs, by simp [hw', word_cons]⟩
    · obtain ⟨s, hsP, rfl⟩ := ihc w rfl
      refine ⟨by grind, fun w' hw ↦ ?_, by grind⟩
      obtain rfl := code_injective hw
      exact ⟨s, hsP, by simp⟩
    · obtain rfl := ih1 rfl
      refine ⟨by grind, fun w hw ↦ ?_, by grind⟩
      obtain rfl := code_injective hw
      exact ⟨[], by simp, rfl⟩
    · grind

private theorem path_letters {r w : ℕ → Action} :
    ∀ {a : List Action}, (autLTS (letters r w)).MTr 0 a 1 →
      ∃ l : List Bool, a = l.flatMap (fun b ↦ [r b.toNat, w b.toNat]) ++ [r 2, w 2]
  | [], h => by simp at h
  | [_], h => by simp [autLTS, letters] at h
  | x :: y :: a, h => by
    obtain ⟨s, hx, h⟩ := LTS.MTr.cons_iff.mp h
    obtain ⟨t, hy, h⟩ := LTS.MTr.cons_iff.mp h
    -- Two steps either complete a bit and return to `0`, or finish at `1`.
    have step : (∃ b : Bool, x = r b.toNat ∧ y = w b.toNat ∧ t = 0) ∨
        (x = r 2 ∧ y = w 2 ∧ t = 1) := by
      simp only [letters, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hx hy
      rw [Bool.exists_bool]
      grind
    rcases step with ⟨b, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨l, rfl⟩ := path_letters h
      exact ⟨b :: l, rfl⟩
    · cases h with
      | refl => exact ⟨[], rfl⟩
      | stepL ht _ => simp [letters] at ht

private theorem path_transW {p : ℕ} {a : List Action} (h : (autLTS (transW p)).MTr 0 a 1) :
    ∃ l : List Bool, recvdBy p a = l.map (fun b ↦ (0, p, b.toNat)) ++ [(0, p, 2)] ∧
      sentTo 3 a = l.map (fun b ↦ (p, 3, b.toNat)) ++ [(p, 3, 2)] := by
  obtain ⟨l, rfl⟩ := path_letters h
  exact ⟨l, by simp [recvdBy, sentTo, List.filterMap_flatMap, List.map_eq_flatMap]⟩

/-- The letters the checker receives from both relays, end markers included. -/
private def pairs (l : List Bool) : List Message :=
  l.flatMap (fun b ↦ [(1, 3, b.toNat), (2, 3, b.toNat)]) ++ [(1, 3, 2), (2, 3, 2)]

private theorem path_transL {a : List Action} (h : (autLTS transL).MTr 0 a 1) :
    ∃ l : List Bool, recvdBy 3 a = pairs l := by
  obtain ⟨l, rfl⟩ := path_letters h
  exact ⟨l, by simp [recvdBy, pairs, List.filterMap_flatMap]⟩

private theorem filter_pairs (l : List Bool) (p : ℕ) (hp : p = 1 ∨ p = 2) :
    (pairs l).filter (fun m ↦ m.1 = p) = l.map (fun b ↦ (p, 3, b.toNat)) ++ [(p, 3, 2)] := by
  rcases hp with rfl | rfl <;> simp [pairs, List.filter_flatMap, List.map_eq_flatMap]

private theorem toNat_ne_two (b : Bool) : b.toNat ≠ 2 := by
  cases b <;> decide

private theorem sentTo_word (s : List (Post.Domino Bool)) :
    sentTo 1 (word s) = (Post.top s).map (fun b ↦ (0, 1, b.toNat)) ∧
      sentTo 2 (word s) = (Post.bottom s).map (fun b ↦ (0, 2, b.toNat)) := by
  simp [word, guess, acts, sentTo, Post.top, Post.bottom, List.filterMap_flatMap,
    List.map_flatMap]

private theorem transW_send {p s s' : ℕ} {m : Message} (h : (s, (true, m), s') ∈ transW p) :
    m.2.1 = 3 := by
  have key : ∀ t ∈ transW p, t.2.1.1 = true → t.2.1.2.2.1 = 3 := by simp [transW, letters]
  exact key _ h rfl

private theorem transL_recv {s s' : ℕ} {act : Action} (h : (s, act, s') ∈ transL) :
    act.1 = false := by
  have key : ∀ t ∈ transL, t.2.1.1 = false := by simp [transL, letters]
  exact key _ h

/-- The sender of a send to the relays `1` and `2` is the guesser `0`. -/
private theorem sender_eq_zero {P : List (Post.Domino Bool)} {p s s' : ℕ} {m : Message}
    (h : (s, (true, m), s') ∈ (automaton (net P) p).2.1) (hq : m.2.1 = 1 ∨ m.2.1 = 2) :
    p = 0 := by
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with
    rfl | rfl | rfl | rfl | rfl | hp
  · rfl
  · have := transW_send h
    omega
  · have := transW_send h
    omega
  · simpa using transL_recv h
  · simp at h
  · rw [automaton_net_of_le P hp] at h
    simp at h

private theorem letter_injective (p q : ℕ) :
    Function.Injective fun b : Bool ↦ ((p, q, b.toNat) : Message) := by
  intro b b' h
  cases b <;> cases b' <;> simp_all

/-- Letters from `p` to `q`, followed by the end marker, determine the word. -/
private theorem eq_of_letters {p q : ℕ} {u v : List Bool} {r : List Message}
    (h : u.map (fun b ↦ ((p, q, b.toNat) : Message)) ++ [(p, q, 2)] =
      v.map (fun b ↦ ((p, q, b.toNat) : Message)) ++ [(p, q, 2)] ++ r) : u = v := by
  rw [List.append_assoc, List.singleton_append] at h
  exact List.map_injective_iff.mpr (letter_injective p q)
    ((List.append_cons_inj_of_notMem (by simp [toNat_ne_two]) (by simp)).mp h).1

private theorem pcp_of_run {P : List (Post.Domino Bool)} {e : List Action} {c : MailboxConfig}
    (h : MailboxRun (net P) (mailboxInit (net P)) e c) (hc : IsFinal (net P) c.state) :
    Post.PCP P := by
  have hfin : ∀ p < 5, c.state p ∈ (automaton (net P) p).2.2 := fun p hp ↦
    hc p (by simpa using hp)
  have e0 : c.state 0 = 2 := by simpa using hfin 0 (by omega)
  have e3 : c.state 3 = 1 := by simpa using hfin 3 (by omega)
  have hI := run_proj h 0
  have hL := run_proj h 3
  rw [e0] at hI
  rw [e3] at hL
  obtain ⟨s, hs, hsP, hsI⟩ := (path_transI (σ := 0) hI rfl).1 rfl
  obtain ⟨l, hl⟩ := path_transL hL
  -- Compare the word sent to each relay with the one the checker reads from it.
  have relay_word : ∀ p, (p = 1 ∨ p = 2) → ∀ v : List Bool,
      sentTo p (word s) = v.map (fun b ↦ (0, p, b.toNat)) → v = l := by
    intro p hp v hv
    have hN : automaton (net P) p = (0, transW p, [1]) := by rcases hp with rfl | rfl <;> rfl
    have hW := run_proj h p
    have hcp := hfin p (by omega)
    rw [hN, List.mem_singleton] at hcp
    rw [hN, hcp, show (mailboxInit (net P)).state p = 0 from init_state_net P p] at hW
    obtain ⟨l', hr', hs'⟩ := path_transW hW
    have hsend : sentTo p (proj 0 e) = sentTo p e := sentTo_proj_of fun act hact h1 h2 ↦ by
      obtain ⟨s₁, s₂, hm⟩ := run_label h act hact
      obtain ⟨b, m⟩ := act
      subst h1 h2
      exact sender_eq_zero hm hp
    have hbp := run_buffer h p
    rw [← hsend, hsI, ← recvdBy_proj, hr', sentTo_append, hv] at hbp
    have hb3 := congrArg (List.filter fun m : Message ↦ m.1 = p) (run_buffer h 3)
    rw [List.filter_append, List.filter_append, ← sentTo_proj, hs', ← recvdBy_proj, hl,
      filter_pairs l p hp] at hb3
    have hv' : v = l' := by
      apply eq_of_letters (p := 0) (q := p) (r := c.buffer p)
      rcases hp with rfl | rfl <;> exact hbp
    exact hv'.trans (eq_of_letters (by simpa [mailboxInit] using hb3))
  obtain ⟨htop, hbottom⟩ := sentTo_word s
  exact ⟨s, hs, hsP, (relay_word 1 (.inl rfl) _ htop).trans
    (relay_word 2 (.inr rfl) _ hbottom).symm⟩

/-! ### A PCP solution gives a final mailbox run -/

private theorem path_chain {δ : List Transition} :
    ∀ w : List Action, (∀ t ∈ chain w, t ∈ δ) → (autLTS δ).MTr (code w) w (code [])
  | [], _ => .refl
  | _ :: w, h => .stepL (h _ List.mem_cons_self)
      (path_chain w fun t ht ↦ h t (List.mem_cons_of_mem _ ht))

private theorem mem_transI_of_mem {P : List (Post.Domino Bool)} {d : Post.Domino Bool}
    (hd : d ∈ P) {t : Transition}
    (ht : t ∈ (0, guess, code (acts d)) :: (code [], guess, code (acts d)) :: chain (acts d)) :
    t ∈ transI P :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, hd, ht⟩)

private theorem path_word {P : List (Post.Domino Bool)} :
    ∀ s : List (Post.Domino Bool), (∀ d ∈ s, d ∈ P) →
      (autLTS (transI P)).MTr (code []) (word s) (code [])
  | [], _ => .refl
  | d :: s, h => by
    have hd := h d List.mem_cons_self
    rw [word_cons]
    exact .stepL (mem_transI_of_mem hd (by simp))
      (LTS.MTr.comp _ (path_chain (acts d) fun t ht ↦ mem_transI_of_mem hd (by simp [ht]))
        (path_word s fun d' hd' ↦ h d' (List.mem_cons_of_mem _ hd')))

private theorem path_I {P s : List (Post.Domino Bool)} (hne : s ≠ []) (hs : ∀ d ∈ s, d ∈ P) :
    (autLTS (transI P)).MTr 0 (word s ++ endActs) 2 := by
  obtain ⟨d, s, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd := hs d List.mem_cons_self
  have hend : (autLTS (transI P)).MTr (code []) endActs 2 :=
    .stepL (s2 := 1) (List.mem_append_right _ (by simp))
      (.stepL (List.mem_append_right _ (by simp)) .refl)
  rw [word_cons, List.cons_append, List.append_assoc]
  exact .stepL (mem_transI_of_mem hd (by simp))
    (LTS.MTr.comp _ (path_chain (acts d) fun t ht ↦ mem_transI_of_mem hd (by simp [ht]))
      (LTS.MTr.comp _ (path_word s fun d' hd' ↦ hs d' (List.mem_cons_of_mem _ hd')) hend))

private theorem path_letter (r w : ℕ → Action) (b : Bool) :
    (autLTS (letters r w)).MTr 0 [r b.toNat, w b.toNat] 0 :=
  .stepL (s2 := 3 + b.toNat) (by cases b <;> simp [letters])
    (.stepL (by cases b <;> simp [letters]) .refl)

private theorem path_end (r w : ℕ → Action) : (autLTS (letters r w)).MTr 0 [r 2, w 2] 1 :=
  .stepL (s2 := 2) (by simp [letters]) (.stepL (by simp [letters]) .refl)

/-- Suppose every choice of `r, w` admits the path `[r a, w a]` from `0` to `σ` in
`letters r w`. In the network for any `P`, start both relays and the checker in state `0`,
with `(0, p, a)` at the head of relay `p`'s mailbox for `p = 1, 2` and the checker's mailbox
empty. They can reach state `σ` with those heads removed, the tails intact, the checker's
mailbox empty and the states of `0` and `4` unchanged. -/
private theorem round (P : List (Post.Domino Bool)) {a σ : ℕ}
    (ha : ∀ r w, (autLTS (letters r w)).MTr 0 [r a, w a] σ) {R₁ R₂ : List Message}
    (c : MailboxConfig) (h1 : c.state 1 = 0) (h2 : c.state 2 = 0) (h3 : c.state 3 = 0)
    (hb1 : c.buffer 1 = (0, 1, a) :: R₁) (hb2 : c.buffer 2 = (0, 2, a) :: R₂)
    (hb3 : c.buffer 3 = []) :
    ∃ c', Reach (net P) c c' ∧ c'.state 0 = c.state 0 ∧ c'.state 1 = σ ∧ c'.state 2 = σ ∧
      c'.state 3 = σ ∧ c'.state 4 = c.state 4 ∧ c'.buffer 1 = R₁ ∧ c'.buffer 2 = R₂ ∧
      c'.buffer 3 = [] := by
  have hW : ∀ p, (autLTS (transW p)).MTr 0 [(false, (0, p, a)), (true, (p, 3, a))] σ :=
    fun p ↦ ha _ _
  have hL : (autLTS transL).MTr 0 [(false, (1, 3, a)), (false, (2, 3, a))] σ := ha _ _
  obtain ⟨c₁, hr₁, hs₁, hq₁⟩ := reach_of_path (N := net P) (p := 1) (hW 1)
    (by simp [actor]) (by simp) R₁ c h1 (by simp [hb1])
  obtain ⟨c₂, hr₂, hs₂, hq₂⟩ := reach_of_path (N := net P) (p := 2) (hW 2)
    (by simp [actor]) (by simp) R₂ c₁ (by simp [hs₁, h2]) (by simp [hq₁, hb2])
  obtain ⟨c₃, hr₃, hs₃, hq₃⟩ := reach_of_path (N := net P) (p := 3) hL
    (by simp [actor]) (by simp) [] c₂ (by simp [hs₂, hs₁, h3]) (by simp [hq₂, hq₁, hb3])
  exact ⟨c₃, hr₁.trans (hr₂.trans hr₃), by simp [hs₃, hs₂, hs₁, hq₃, hq₂, hq₁]⟩

/-- Once the guesser is done, the relays forward the letters in lockstep and the checker
receives them alternately. -/
private theorem lockstep (P : List (Post.Domino Bool)) :
    ∀ (l : List Bool) (c : MailboxConfig), c.state 1 = 0 → c.state 2 = 0 → c.state 3 = 0 →
      c.buffer 1 = l.map (fun b ↦ (0, 1, b.toNat)) ++ [(0, 1, 2)] →
      c.buffer 2 = l.map (fun b ↦ (0, 2, b.toNat)) ++ [(0, 2, 2)] → c.buffer 3 = [] →
      ∃ c', Reach (net P) c c' ∧ c'.state 0 = c.state 0 ∧ c'.state 1 = 1 ∧ c'.state 2 = 1 ∧
        c'.state 3 = 1 ∧ c'.state 4 = c.state 4
  | [], c, h1, h2, h3, hb1, hb2, hb3 => by
    obtain ⟨c₁, hr, s₀, s₁, s₂, s₃, s₄, -⟩ := round P path_end c h1 h2 h3 hb1 hb2 hb3
    exact ⟨c₁, hr, s₀, s₁, s₂, s₃, s₄⟩
  | b :: l, c, h1, h2, h3, hb1, hb2, hb3 => by
    obtain ⟨c₁, hr, s₀, s₁, s₂, s₃, s₄, q₁, q₂, q₃⟩ :=
      round P (path_letter · · b) c h1 h2 h3 hb1 hb2 hb3
    obtain ⟨c₂, hr', h₀, h₁, h₂, h₃, h₄⟩ := lockstep P l c₁ s₁ s₂ s₃ q₁ q₂ q₃
    exact ⟨c₂, hr.trans hr', h₀.trans s₀, h₁, h₂, h₃, h₄.trans s₄⟩

private theorem recvdBy_eq_nil {q : ℕ} {a : List Action} (h : ∀ x ∈ a, x.1 = true) :
    recvdBy q a = [] :=
  List.filterMap_eq_nil_iff.mpr fun x hx ↦ by simp [h x hx]

private theorem sentTo_eq_nil {q : ℕ} {a : List Action} (h : ∀ x ∈ a, x.2.2.1 ≠ q) :
    sentTo q a = [] :=
  List.filterMap_eq_nil_iff.mpr fun x hx ↦ by simp [h x hx]

private theorem mem_word_endActs {s : List (Post.Domino Bool)} {x : Action}
    (hx : x ∈ word s ++ endActs) :
    x.1 = true ∧ x.2.1 = 0 ∧ (x.2.2.1 = 1 ∨ x.2.2.1 = 2 ∨ x.2.2.1 = 4) := by
  simp only [word, endActs, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with ⟨d, -, rfl | hx⟩ | rfl | rfl
  · simp [guess]
  · obtain ⟨h1, h2, h3⟩ := mem_acts hx
    exact ⟨h1, h2, by omega⟩
  · simp
  · simp

private theorem run_of_pcp {P : List (Post.Domino Bool)} (h : Post.PCP P) :
    ∃ e c, MailboxRun (net P) (mailboxInit (net P)) e c ∧ IsFinal (net P) c.state := by
  obtain ⟨s, hne, hmem, heq⟩ := h
  obtain ⟨c₁, hr₁, hs₁, hq₁⟩ := reach_of_path (N := net P) (p := 0) (path_I hne hmem)
    (fun x hx ↦ by
      obtain ⟨h1, h2, -⟩ := mem_word_endActs hx
      simp [actor, h1, h2])
    (fun x hx _ ↦ by have := (mem_word_endActs hx).2.2; omega) [] (mailboxInit (net P)) rfl
    (by rw [recvdBy_eq_nil fun x hx ↦ (mem_word_endActs hx).1]; rfl)
  obtain ⟨c₂, hr₂, h0, h1, h2, h3, h4⟩ := lockstep P (Post.top s) c₁
    (by simp [hs₁, mailboxInit]) (by simp [hs₁, mailboxInit]) (by simp [hs₁, mailboxInit])
    (by simp [hq₁, mailboxInit, sentTo_word, endActs])
    (by simp [hq₁, mailboxInit, sentTo_word, endActs, heq])
    (by
      simp only [hq₁, mailboxInit, Function.update_apply, List.nil_append]
      exact sentTo_eq_nil fun x hx ↦ by have := (mem_word_endActs hx).2.2; omega)
  obtain ⟨e, he⟩ := hr₁.trans hr₂
  refine ⟨e, c₂, he, fun p hp ↦ ?_⟩
  rw [length_net] at hp
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl | rfl | rfl
  · simp [h0, hs₁]
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp [h4, hs₁, mailboxInit]

/-! ### Computability of the reduction -/

private theorem primrec_code : Primrec code :=
  Primrec.nat_add.comp Primrec.encode (Primrec.const 3)

private theorem primrec_chain : Primrec chain := by
  have hx : Primrec fun p : List Action × (Action × List Action × List Transition) ↦ p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hw : Primrec fun p : List Action × (Action × List Action × List Transition) ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec fun p : List Action × (Action × List Action × List Transition) ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hh := Primrec.list_cons.comp (Primrec.pair (primrec_code.comp (Primrec.list_cons.comp hx hw))
    (Primrec.pair hx (primrec_code.comp hw))) ht
  refine (Primrec.list_rec Primrec.id (Primrec.const []) hh.to₂).of_eq fun w ↦ ?_
  induction w with
  | nil => rfl
  | cons x w ih => exact congrArg (List.cons (code (x :: w), x, code w)) ih

private theorem primrec_acts : Primrec acts :=
  Primrec.list_append.comp
    (Primrec.list_map Primrec.fst
      ((Primrec.dom_finite fun b : Bool ↦ ((true, (0, 1, b.toNat)) : Action)).comp
        Primrec.snd).to₂)
    (Primrec.list_map Primrec.snd
      ((Primrec.dom_finite fun b : Bool ↦ ((true, (0, 2, b.toNat)) : Action)).comp
        Primrec.snd).to₂)

private theorem primrec_net : Primrec net := by
  have hca : Primrec fun d : Post.Domino Bool ↦ code (acts d) := primrec_code.comp primrec_acts
  have hG : Primrec fun d : Post.Domino Bool ↦ ((0, guess, code (acts d)) ::
      (code [], guess, code (acts d)) :: chain (acts d) : List Transition) :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const guess) hca))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const (code [])) (Primrec.pair (Primrec.const guess) hca))
        (primrec_chain.comp primrec_acts))
  have hI : Primrec transI :=
    Primrec.list_append.comp (Primrec.list_flatMap Primrec.id (hG.comp Primrec.snd).to₂)
      (Primrec.const _)
  exact Primrec.list_cons.comp
    (Primrec.pair (Primrec.const 0) (Primrec.pair hI (Primrec.const [2]))) (Primrec.const _)

/-! ### The reduction -/

private theorem wellFormed_and_synchronizable_iff (P : List (Post.Domino Bool)) :
    WellFormed (net P) ∧ Synchronizable (net P) ↔ ¬Post.PCP P := by
  rw [Synchronizable, syncTraces_net]
  constructor
  · rintro ⟨-, hm⟩ hP
    obtain ⟨e, c, hr, hf⟩ := run_of_pcp hP
    have : sends e ∈ mailboxTraces (net P) := ⟨e, c, hr, hf, rfl⟩
    rw [hm] at this
    exact this
  · intro hP
    refine ⟨wellFormed_net P, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro w ⟨e, c, hr, hf, -⟩
    exact hP (pcp_of_run hr hf)

/-- **Generalized synchronizability of mailbox systems is undecidable.** No multi-stack Turing
machine decides, for a network of communicating finite automata with arbitrary final states
(given as concrete data: finitely many participants, finite automata whose transitions are
sends and receives of the participant on messages between distinct participants), whether the
network is well formed and its mailbox system is synchronizable, that is, the send projections
of the executions reaching a configuration where every participant is in a final state are the
same under mailbox (one FIFO buffer per receiver) and under synchronous communication.
This is Theorem 3.5 of C. Di Giusto, L. Laversa and K. Peters, *Synchronisability in Mailbox
Communication*, EXPRESS/SOS 2024, EPTCS 412 (2024), 19–34, doi:10.4204/EPTCS.412.3. -/
theorem not_tm2Decidable_synchronizable :
    ¬TM2Decidable fun N : Network ↦ WellFormed N ∧ Synchronizable N := by
  intro h
  have h' := (tm2Decidable_of_manyOneReducible
    (p := fun P : List (Post.Domino Bool) ↦ ¬Post.PCP P)
    ⟨net, primrec_net.to_comp, fun P ↦ (wellFormed_and_synchronizable_iff P).symm⟩ h).not
  simp only [not_not] at h'
  exact not_tm2Decidable_pcp_bool h'

end Cslib.Decidability.MailboxSynchronizability
