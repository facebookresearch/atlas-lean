/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Logic.Relation

/-!
# Rendez-vous protocols with non-blocking semantics

A rendez-vous protocol is run by any number of identical processes, which synchronize in pairs on
messages: a process requests a rendez-vous by sending a message, and another process answers it by
receiving that message. A configuration is a finite multiset of states, counting the processes in
each state. Under the non-blocking semantics a process may also send a message that no other
process can receive, and then move on alone.

## Main definitions

* `Cslib.Distributed.RendezVous.Action`: the internal action `τ`, the requests `!m` and the
  answers `?m`.
* `Cslib.Distributed.RendezVous.Protocol`: a rendez-vous protocol `(Q, Σ, q_in, q_f, T)`.
* `Protocol.Step`: the non-blocking step relation between finite multisets of states.
* `Protocol.IsInitial`: the initial configurations, all of whose processes are in `q_in`.
* `Protocol.IsWaitOnly`: wait-only protocols, whose states split into active states, from which no
  answer leaves, and waiting states, from which only answers leave.
* `Protocol.StateCoverable`, `Protocol.Synchronizable`: the positive instances of the state
  coverability problem and of the synchronization problem.

## Implementation notes

* The source assumes finitely many states, messages and transitions. No definition here needs this,
  so the types `Q` of states and `α` of messages and the set of transitions are arbitrary.
* A step `C → C'` is stated with the multiset `D` of the processes that do not move, as
  `C = q ::ₘ D` and `C' = q' ::ₘ D`. `Protocol.step_iff_tsub` gives the page's form: the source's
  rules with multiset differences such as `C - {q}`, and `{q₁, q₂} ≤ C` for a rendez-vous.
* The step relation is defined on all finite multisets of states. The empty multiset has no step
  (`Protocol.Step.ne_zero`), and a step keeps the number of processes (`Protocol.Step.card_eq`),
  as the source asks of the two configurations of a step.
* Further basic facts, left undocumented: `Protocol.isInitial_iff` (the initial configurations are
  the multisets `Multiset.replicate n q_in` with `n ≥ 1`), `Protocol.isWaitOnly_iff` (a protocol is
  wait-only exactly when no answer leaves `q_in` and no state with an outgoing answer has an
  outgoing request or internal action) and `Protocol.Synchronizable.stateCoverable`.

## References

* [L. Guillou, A. Sangnier and N. Sznajder, *Safety Analysis of Parameterised Networks with
  Non-Blocking Rendez-Vous* (Definition 2.1 and the semantics after it in §2.1; §2.2;
  §5.1)][guillou2023nonblocking]
-/

@[expose] public section

namespace Cslib.Distributed.RendezVous

/-- **Actions of rendez-vous protocols.** For a type $\Sigma$ of messages, possibly infinite, the
actions are the internal action $\tau$, the request $!m$ (sending the message $m$) and the answer
$?m$ (receiving the message $m$), for each $m \in \Sigma$.

Source: introduced here, for the primitives $\{\tau\} \cup \{!m, ?m : m \in \Sigma\}$ of
[L. Guillou, A. Sangnier and N. Sznajder, *Safety Analysis of Parameterised Networks with
Non-Blocking Rendez-Vous* (§2.1)][guillou2023nonblocking], which are defined there for a finite
alphabet $\Sigma$. -/
inductive Action (α : Type*) where
  /-- The internal action $\tau$. -/
  | internal
  /-- The request $!m$, sending the message $m$. -/
  | request (m : α)
  /-- The answer $?m$, receiving the message $m$. -/
  | answer (m : α)
  deriving DecidableEq

/-- **Rendez-vous protocols.** A rendez-vous protocol $\mathcal P = (Q, \Sigma, q_{in}, q_f, T)$
over a type $Q$ of states and a type $\Sigma$ of messages consists of an initial state
$q_{in} \in Q$, a final state $q_f \in Q$ and a set $T \subseteq Q \times A \times Q$ of
transitions, where the actions $A$ are the internal action $\tau$, the requests $!m$ and the
answers $?m$ for $m \in \Sigma$. The types $Q$ and $\Sigma$ and the set $T$ may be infinite.

Source: introduced here, for the rendez-vous protocols of [L. Guillou, A. Sangnier and
N. Sznajder, *Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous*
(Definition 2.1)][guillou2023nonblocking], which are defined there with finite $Q$, $\Sigma$
and $T$. -/
structure Protocol (Q α : Type*) where
  /-- The initial state $q_{in}$. -/
  init : Q
  /-- The final state $q_f$. -/
  final : Q
  /-- The set $T$ of transitions: $(q, a, q') \in T$ is a transition from $q$ to $q'$ with
  action $a$. -/
  trans : Set (Q × Action α × Q)

namespace Protocol

variable {Q α : Type*} (P : Protocol Q α)

/-- **Non-blocking steps of a rendez-vous protocol.** Let $\mathcal P = (Q, \Sigma, q_{in}, q_f,
T)$ be a rendez-vous protocol, whose transitions carry the internal action $\tau$, a request $!m$
(sending the message $m \in \Sigma$) or an answer $?m$ (receiving $m$). Describe the processes by
a finite multiset $C$ of states, where $C(q)$ is the number of processes in state $q$. The
non-blocking step relation $C \to C'$ between finite multisets of states holds exactly when, for
some finite multiset $D$ of states (the processes that do not move), one of the following holds:

- (internal) for some states $q, q'$ with $(q, \tau, q') \in T$: $C = D + \{q\}$ and
  $C' = D + \{q'\}$;
- (rendez-vous) for some $m \in \Sigma$ and some states $q_1, q_1', q_2, q_2'$ with
  $(q_1, !m, q_1') \in T$ and $(q_2, ?m, q_2') \in T$: $C = D + \{q_1, q_2\}$ and
  $C' = D + \{q_1', q_2'\}$;
- (non-blocking request) for some $m \in \Sigma$ and some states $q_1, q_1'$ with
  $(q_1, !m, q_1') \in T$, where no state $q_2$ in $D$ has a transition $(q_2, ?m, q_2') \in T$
  for any state $q_2'$: $C = D + \{q_1\}$ and $C' = D + \{q_1'\}$.

Here $\{q\}$ is the multiset with the single element $q$, $\{q_1, q_2\}$ is the multiset with the
elements $q_1$ and $q_2$ (twice $q_1$ if $q_1 = q_2$), and $+$ adds multiplicities.

Source: introduced here, for the non-blocking semantics of [L. Guillou, A. Sangnier and
N. Sznajder, *Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous* (§2.1, rules
(internal), (rendez-vous) and (non-blocking request))][guillou2023nonblocking], which is defined
there for protocols with finite $Q$, $\Sigma$ and $T$, between nonempty multisets with equally many
elements, with $C - \{q\}$, $C - \{q_1, q_2\}$ and $C - \{q_1\}$ in place of $D$. -/
inductive Step : Multiset Q → Multiset Q → Prop
  /-- (internal) A process in `q` takes the internal transition `(q, τ, q')`. -/
  | internal {q q' : Q} (D : Multiset Q) (h : (q, Action.internal, q') ∈ P.trans) :
      Step (q ::ₘ D) (q' ::ₘ D)
  /-- (rendez-vous) A process in `q₁` sends `m` along `(q₁, !m, q₁')` and another process, in
  `q₂`, receives it along `(q₂, ?m, q₂')`. -/
  | rendezVous {m : α} {q₁ q₁' q₂ q₂' : Q} (D : Multiset Q)
      (h₁ : (q₁, Action.request m, q₁') ∈ P.trans) (h₂ : (q₂, Action.answer m, q₂') ∈ P.trans) :
      Step (q₁ ::ₘ q₂ ::ₘ D) (q₁' ::ₘ q₂' ::ₘ D)
  /-- (non-blocking request) A process in `q₁` sends `m` along `(q₁, !m, q₁')` while no other
  process is in a state with an outgoing transition labelled `?m`. -/
  | nonBlocking {m : α} {q₁ q₁' : Q} (D : Multiset Q)
      (h₁ : (q₁, Action.request m, q₁') ∈ P.trans)
      (hD : ∀ q₂ ∈ D, ∀ q₂' : Q, (q₂, Action.answer m, q₂') ∉ P.trans) :
      Step (q₁ ::ₘ D) (q₁' ::ₘ D)

/-- **Initial configurations of a rendez-vous protocol.** For a rendez-vous protocol
$\mathcal P$ with states $Q$ and initial state $q_{in}$, a finite multiset $C$ of states is an
initial configuration if $C$ is nonempty and every element of $C$ is $q_{in}$, that is,
$C(q) = 0$ for every state $q \ne q_{in}$, where $C(q)$ is the number of times $q$ occurs in $C$.

Source: introduced here, for the initial configurations of [L. Guillou, A. Sangnier and
N. Sznajder, *Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous*
(§2.1)][guillou2023nonblocking], which are defined there for protocols with finitely many states,
configurations being nonempty multisets there. -/
def IsInitial (C : Multiset Q) : Prop :=
  C ≠ 0 ∧ ∀ q ∈ C, q = P.init

/-- **Wait-only rendez-vous protocols.** A rendez-vous protocol
$\mathcal P = (Q, \Sigma, q_{in}, q_f, T)$, whose transitions carry the internal action $\tau$, a
request $!m$ (sending the message $m \in \Sigma$) or an answer $?m$ (receiving $m$), is wait-only
if $Q$ is the disjoint union of a set $Q_A$ of active states with $q_{in} \in Q_A$ and a set $Q_W$
of waiting states, which may be empty, such that, for all states $q, q'$: if $(q, ?m, q') \in T$
for some $m \in \Sigma$, then $q \notin Q_A$; and if $(q, \tau, q') \in T$, or
$(q, !m, q') \in T$ for some $m \in \Sigma$, then $q \notin Q_W$.

Source: introduced here, for the wait-only protocols of [L. Guillou, A. Sangnier and
N. Sznajder, *Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous*
(§5.1)][guillou2023nonblocking], which are defined there for protocols with finite $Q$, $\Sigma$
and $T$, with $Q$ partitioned into $Q_A$ and $Q_W$. -/
def IsWaitOnly : Prop :=
  ∃ QA QW : Set Q, IsCompl QA QW ∧ P.init ∈ QA ∧
    (∀ (q : Q) (m : α) (q' : Q), (q, Action.answer m, q') ∈ P.trans → q ∉ QA) ∧
    (∀ (q : Q) (m : α) (q' : Q), (q, Action.request m, q') ∈ P.trans → q ∉ QW) ∧
    (∀ q q' : Q, (q, Action.internal, q') ∈ P.trans → q ∉ QW)

/-- **State coverability for rendez-vous protocols.** A rendez-vous protocol
$\mathcal P = (Q, \Sigma, q_{in}, q_f, T)$ is a positive instance of the state coverability problem
if there are an initial configuration $C_0$, that is, a nonempty finite multiset all of whose
elements are $q_{in}$, and a finite multiset $C$ of states with $C_0 \to^* C$ and $q_f \in C$, that
is, $C(q_f) > 0$, where $C(q_f)$ is the number of times $q_f$ occurs in $C$. Here $\to^*$ is the
reflexive transitive closure of the non-blocking step relation $\to$ of $\mathcal P$, whose steps
are an internal action of one process, a rendez-vous of two processes on a message, and a request
of one process that no other process can answer. The number of processes is not fixed: it is
chosen by the initial configuration $C_0$.

Source: introduced here, for the state coverability problem SCover of [L. Guillou, A. Sangnier
and N. Sznajder, *Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous*
(§2.2)][guillou2023nonblocking], which is defined there for protocols with finite $Q$, $\Sigma$
and $T$. -/
def StateCoverable : Prop :=
  ∃ C₀ C, P.IsInitial C₀ ∧ Relation.ReflTransGen P.Step C₀ C ∧ P.final ∈ C

/-- **Synchronization for rendez-vous protocols.** A rendez-vous protocol
$\mathcal P = (Q, \Sigma, q_{in}, q_f, T)$ is a positive instance of the synchronization problem
if there are an initial configuration $C_0$, that is, a nonempty finite multiset all of whose
elements are $q_{in}$, and a finite multiset $C$ of states with $C_0 \to^* C$ and every element of
$C$ equal to $q_f$. Here $\to^*$ is the reflexive transitive closure of the non-blocking step
relation $\to$ of $\mathcal P$, whose steps are an internal action of one process, a rendez-vous
of two processes on a message, and a request of one process that no other process can answer. The
number of processes is not fixed: it is chosen by the initial configuration $C_0$.

Source: introduced here, for the synchronization problem Synchro of [L. Guillou, A. Sangnier and
N. Sznajder, *Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous*
(§2.2)][guillou2023nonblocking], which is defined there for protocols with finite $Q$, $\Sigma$
and $T$. -/
def Synchronizable : Prop :=
  ∃ C₀ C, P.IsInitial C₀ ∧ Relation.ReflTransGen P.Step C₀ C ∧ ∀ q ∈ C, q = P.final

variable {P}

-- A step keeps the number of processes.
theorem Step.card_eq {C C' : Multiset Q} (h : P.Step C C') : C'.card = C.card := by
  cases h <;> simp

-- No step starts from the empty multiset.
theorem Step.ne_zero {C C' : Multiset Q} (h : P.Step C C') : C ≠ 0 := by
  cases h <;> simp

-- Reachability keeps the number of processes.
theorem card_eq_of_reflTransGen {C C' : Multiset Q} (h : Relation.ReflTransGen P.Step C C') :
    C'.card = C.card := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [hstep.card_eq, ih]

-- The initial configurations are the multisets with `n ≥ 1` copies of `q_in`.
theorem isInitial_iff {C : Multiset Q} :
    P.IsInitial C ↔ ∃ n, 0 < n ∧ C = Multiset.replicate n P.init := by
  constructor
  · rintro ⟨hC, hq⟩
    exact ⟨C.card, Multiset.card_pos.2 hC, Multiset.eq_replicate_card.2 hq⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨?_, fun q hq => Multiset.eq_of_mem_replicate hq⟩
    rw [← Multiset.card_pos, Multiset.card_replicate]
    exact hn

-- The step relation in the page's form, with multiset differences: `C(q) > 0` and
-- `C' = C - {q} + {q'}`; `{q₁, q₂} ≤ C` and `C' = C - {q₁, q₂} + {q₁', q₂'}`; `C(q₁) > 0`,
-- `(C - {q₁})(q₂) = 0` for every transition `(q₂, ?m, q₂')`, and `C' = C - {q₁} + {q₁'}`.
theorem step_iff_tsub [DecidableEq Q] {C C' : Multiset Q} : P.Step C C' ↔
    (∃ q q' : Q, (q, Action.internal, q') ∈ P.trans ∧ 0 < C.count q ∧ C' = C - {q} + {q'}) ∨
    (∃ (m : α) (q₁ q₁' q₂ q₂' : Q), (q₁, Action.request m, q₁') ∈ P.trans ∧
      (q₂, Action.answer m, q₂') ∈ P.trans ∧ {q₁, q₂} ≤ C ∧
      C' = C - {q₁, q₂} + {q₁', q₂'}) ∨
    (∃ (m : α) (q₁ q₁' : Q), (q₁, Action.request m, q₁') ∈ P.trans ∧ 0 < C.count q₁ ∧
      (∀ q₂ q₂' : Q, (q₂, Action.answer m, q₂') ∈ P.trans → (C - {q₁}).count q₂ = 0) ∧
      C' = C - {q₁} + {q₁'}) := by
  have pair (a b : Q) (D : Multiset Q) : a ::ₘ b ::ₘ D = D + {a, b} := by
    rw [Multiset.add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  have single (a : Q) (D : Multiset Q) : a ::ₘ D = D + {a} := by
    rw [Multiset.add_comm, Multiset.singleton_add]
  constructor
  · rintro (⟨D, h⟩ | ⟨D, h₁, h₂⟩ | ⟨D, h₁, hD⟩)
    · refine Or.inl ⟨_, _, h, by simp, ?_⟩
      rw [Multiset.sub_singleton, Multiset.erase_cons_head, single]
    · refine Or.inr (Or.inl ⟨_, _, _, _, _, h₁, h₂, ?_, ?_⟩)
      · rw [pair]
        exact Multiset.le_add_left _ _
      · conv_rhs => rw [pair]
        rw [Multiset.add_sub_cancel_right, pair]
    · refine Or.inr (Or.inr ⟨_, _, _, h₁, by simp, fun q₂ q₂' h => ?_, ?_⟩)
      · rw [Multiset.sub_singleton, Multiset.erase_cons_head, Multiset.count_eq_zero]
        exact fun hq₂ => hD q₂ hq₂ q₂' h
      · rw [Multiset.sub_singleton, Multiset.erase_cons_head, single]
  · rintro (⟨q, q', h, hq, rfl⟩ | ⟨m, q₁, q₁', q₂, q₂', h₁, h₂, hle, rfl⟩ |
      ⟨m, q₁, q₁', h₁, hq₁, hD, rfl⟩)
    · obtain ⟨D, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.1 hq)
      rw [Multiset.sub_singleton, Multiset.erase_cons_head, ← single]
      exact .internal D h
    · obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.1 hle
      rw [Multiset.add_comm {q₁, q₂} D, Multiset.add_sub_cancel_right, ← pair, ← pair]
      exact .rendezVous D h₁ h₂
    · obtain ⟨D, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.1 hq₁)
      rw [Multiset.sub_singleton, Multiset.erase_cons_head, ← single]
      refine .nonBlocking D h₁ fun q₂ hq₂ q₂' h => ?_
      have := hD q₂ q₂' h
      rw [Multiset.sub_singleton, Multiset.erase_cons_head, Multiset.count_eq_zero] at this
      exact this hq₂

-- A protocol is wait-only exactly when no answer leaves `q_in` and every state with an outgoing
-- answer has only outgoing answers.
theorem isWaitOnly_iff : P.IsWaitOnly ↔
    (∀ (m : α) (q' : Q), (P.init, Action.answer m, q') ∉ P.trans) ∧
    ∀ (q : Q) (m : α) (q₁ : Q) (a : Action α) (q₂ : Q), (q, Action.answer m, q₁) ∈ P.trans →
      (q, a, q₂) ∈ P.trans → ∃ m' : α, a = Action.answer m' := by
  constructor
  · rintro ⟨QA, QW, hc, hinit, hA, hR, hI⟩
    refine ⟨fun m q' h => hA _ _ _ h hinit, fun q m q₁ a q₂ h₁ h₂ => ?_⟩
    have hW : q ∈ QW := by
      rw [← hc.compl_eq]
      exact hA _ _ _ h₁
    cases a with
    | internal => exact absurd hW (hI _ _ h₂)
    | request m' => exact absurd hW (hR _ _ _ h₂)
    | answer m' => exact ⟨m', rfl⟩
  · rintro ⟨hinit, hans⟩
    refine ⟨{q | ∀ (m : α) (q' : Q), (q, Action.answer m, q') ∉ P.trans},
      {q | ∀ (m : α) (q' : Q), (q, Action.answer m, q') ∉ P.trans}ᶜ, isCompl_compl, hinit,
      fun q m q' h hq => hq m q' h, fun q m q' h hq => ?_, fun q q' h hq => ?_⟩
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hq
      obtain ⟨m', q'', h'⟩ := hq
      obtain ⟨m'', hm''⟩ := hans q m' q'' _ q' h' h
      cases hm''
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hq
      obtain ⟨m', q'', h'⟩ := hq
      obtain ⟨m'', hm''⟩ := hans q m' q'' _ q' h' h
      cases hm''

-- A positive instance of the synchronization problem is a positive instance of the state
-- coverability problem.
theorem Synchronizable.stateCoverable (h : P.Synchronizable) : P.StateCoverable := by
  obtain ⟨C₀, C, h₀, hreach, hall⟩ := h
  refine ⟨C₀, C, h₀, hreach, ?_⟩
  have hC : C ≠ 0 := by
    rw [← Multiset.card_pos, card_eq_of_reflTransGen hreach, Multiset.card_pos]
    exact h₀.1
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hC
  exact hall q hq ▸ hq

end Protocol

end Cslib.Distributed.RendezVous
