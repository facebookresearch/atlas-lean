/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.AsyncMessagePassing
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Logic.Relation

/-!
# Dijkstra–Scholten termination detection

Basic messages use the directed computation network; acknowledgements may use its reverse
edges. Batched delivery engages a disengaged nonroot process through one of the batch's basic
messages. Passivity and disengagement are distinct: a passive process can still owe its parent
an acknowledgement while waiting for its own deficit to vanish.
-/

@[expose] public section

namespace Cslib.Distributed.AsyncMessagePassing.DijkstraScholten

open scoped BigOperators

/-- Basic computation messages and control acknowledgements. -/
inductive Message (M : Type*) where
  | basic (value : M)
  | ack
  deriving DecidableEq

/-- The underlying process state, outgoing deficit, and retained engagement obligation. -/
structure State (P Q : Type*) where
  localState : Q
  deficit : ℕ
  parent : Option P

/-- Basic messages in a channel, excluding acknowledgements. -/
def basicMessages {M : Type*} (A : Multiset (Message M)) : Multiset M :=
  A.filterMap fun m => match m with
    | .basic value => some value
    | .ack => none

/-- Delivered basic messages, retaining their senders. -/
def basicDelivery {P M : Type*} (A : Multiset (P × Message M)) : Multiset (P × M) :=
  A.filterMap fun (p, m) => match m with
    | .basic value => some (p, value)
    | .ack => none

/-- The underlying step of process `i` on input `A`: on a computation event (`A = 0`) or an event
delivering a basic message, the underlying transition runs on the delivered basic messages with
their senders; an event delivering only acknowledgements leaves the underlying state unchanged and
sends nothing. -/
noncomputable def basicStep {P Q M : Type*} {G : Digraph P} (π : Protocol G Q M)
    (i : P) (s : State P Q) (A : Multiset (P × Message M)) : Q × Multiset (P × M) := by
  classical
  exact if A = 0 ∨ basicDelivery A ≠ 0 then π.trans i s.localState (basicDelivery A)
    else (s.localState, 0)

/-- One overlay step of process `i`. The underlying step runs and its basic messages are sent. A
disengaged process other than the root engages through the first delivered basic message, taking
its sender as parent; every other delivered basic message is acknowledged at once (the root and
an engaged process acknowledge all of them). The deficit decreases by the acknowledgements
received and increases by the basic messages sent. When the process is then passive with zero
deficit, it acknowledges its parent and releases it. -/
noncomputable def step {P Q M : Type*} [DecidableEq P] {G : Digraph P}
    (π : Protocol G Q M) (active : Q → Prop) (root i : P) (s : State P Q)
    (A : Multiset (P × Message M)) : State P Q × Multiset (P × Message M) := by
  classical
  let incoming := (basicDelivery A).map Prod.fst
  let engagement := if i ≠ root ∧ s.parent = none then incoming.toList.head? else none
  let parent := s.parent.or engagement
  let result := basicStep π i s A
  let deficit := s.deficit - (A.filter (fun x => x.2 = .ack)).card + result.2.card
  let replies := (incoming - (engagement.toList : Multiset P)).map
    (fun p => (p, (Message.ack : Message M)))
  let outgoing := result.2.map (fun (p, m) => (p, Message.basic m)) + replies
  exact if ¬active result.1 ∧ deficit = 0 then
    (⟨result.1, deficit, none⟩,
      outgoing + (parent.toList : Multiset P).map (fun p => (p, Message.ack)))
    else (⟨result.1, deficit, parent⟩, outgoing)

/-- The basic network with reverse edges available for acknowledgements. -/
def network {P : Type*} (G : Digraph P) : Digraph P :=
  ⟨fun i j => G.Adj i j ∨ G.Adj j i⟩

/-- The overlay protocol on the network with reverse edges: each process starts in an initial
underlying state with zero deficit and no parent, and its transition is `step`, keeping only the
messages addressed to network neighbours. The filter totalizes the transition on arbitrary local
states and inputs; `terminationDetection_guarantee` states that on reachable configurations it
discards nothing. -/
noncomputable def overlay {P Q M : Type*} [DecidableEq P] {G : Digraph P}
    (π : Protocol G Q M) (active : Q → Prop) (root : P) :
    Protocol (network G) (State P Q) (Message M) := by
  classical
  exact {
    init := fun i => {s | s.localState ∈ π.init i ∧ s.deficit = 0 ∧ s.parent = none}
    trans := fun i s A =>
      let result := step π active root i s A
      (result.1, result.2.filter (fun x => (network G).Adj i x.1))
    adj_of_mem_trans := fun _ _ _ _ h => (Multiset.mem_filter.mp h).2 }

/-- Deficit accounting: the deficit of each process `i` equals the number of basic messages in
transit from `i`, plus the acknowledgements in transit to `i`, plus the processes whose parent is
`i`. -/
def Accounting {P Q M : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (C : Config P (State P Q) (Message M)) : Prop :=
  ∀ i, (C.state i).deficit = ∑ j,
    ((basicMessages (C.chan i j)).card + (C.chan j i).count .ack +
      if (C.state j).parent = some i then 1 else 0)

/-- The parent tree: the root has no parent; whenever `j` is the parent of `i`, `j` is an
in-neighbour of `i` in `G` (`G.Adj j i`) and the parent chain from `i` reaches the root; and every
disengaged process other than the root is passive with zero deficit. -/
def ParentTree {P Q M : Type*} (G : Digraph P) (active : Q → Prop) (root : P)
    (C : Config P (State P Q) (Message M)) : Prop :=
  (C.state root).parent = none ∧
  (∀ i j, (C.state i).parent = some j → G.Adj j i ∧
    Relation.ReflTransGen (fun p q => (C.state p).parent = some q) i root) ∧
  ∀ i, i ≠ root → (C.state i).parent = none →
    ¬active (C.state i).localState ∧ (C.state i).deficit = 0

/-- The root's local termination test: the root is passive and its deficit is zero. -/
def Detected {P Q M : Type*} (active : Q → Prop) (root : P)
    (C : Config P (State P Q) (Message M)) : Prop :=
  ¬active (C.state root).localState ∧ (C.state root).deficit = 0

/-- All processes are passive and all channels, including control channels, are empty. -/
def Quiescent {P Q M : Type*} (active : Q → Prop)
    (C : Config P (State P Q) (Message M)) : Prop :=
  (∀ i, ¬active (C.state i).localState) ∧ ∀ i j, C.chan i j = 0

/-- From time `N`, every underlying process is passive and no further basic message is sent.
Basic messages already in transit may still be delivered; control messages may still be sent. -/
def Stopped {P Q M : Type*} {G : Digraph P} (π : Protocol G Q M) (active : Q → Prop)
    (Cs : ωSequence (Config P (State P Q) (Message M)))
    (es : ωSequence (Event P (Message M))) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → (∀ i, ¬active ((Cs n).state i).localState) ∧
    (basicStep π (es n).proc ((Cs n).state (es n).proc) (es n).delivered).2 = 0

/-- **Termination detection guarantee of the Dijkstra–Scholten overlay.** Let `π` be a protocol
on a finite directed network `G` with a designated root, with decidable equality of processes and
of basic messages, and let `active` say which local states are active. Every allowed initial
state of a process is active exactly when the process is the root (`hinit`), and on empty input a
passive process stays passive and sends no basic message (`hdiffusing`). The overlay runs on `G`
with reverse edges added for acknowledgements; it retains the acknowledgement of the engaging
message, acknowledges every other basic message at once, and detaches when passive with zero
deficit.

At the end of every finite execution of the overlay: deficits are accounted exactly
(`Accounting`); the parent pointers form a tree rooted at the root (`ParentTree`); for every
possible next event, keeping only the messages addressed to network neighbours discards nothing
that `step` sends; and the root's test, passive with zero deficit (`Detected`), implies that
every process is passive and every channel, acknowledgements included, is empty (`Quiescent`).

Let `Cs`, `es` be an infinite execution that is admissible (`Protocol.IsAdmissible`): every
process takes infinitely many events delivering no message, and whenever a message value is in
the channel from `i` to `j` at time `n`, some event of `j` at a time `k ≥ n` delivers that value
from `i`. One such delivery meets the requirement for all identical copies of the value in that
channel. If from time `N` on every process is passive and no basic message is sent (`Stopped`),
then there is `K ≥ N` such that at every time from `K` on the root detects termination, the
system is quiescent, every deficit is zero and no process has a parent.

Source: [E. W. Dijkstra and C. S. Scholten, *Termination detection for diffusing computations*
(invariants P0–P4, Theorems 1 and 2)][dijkstra1979ewd687a], which uses edge deficits and an
environment node without incoming edges that starts the computation once; the source does not
treat the local counters, batched deliveries, neighbour filter or scheduling conditions here.
The EWD archive bibliography lists it as published in [E. W. Dijkstra and C. S. Scholten,
*Termination detection for diffusing computations*][dijkstra1980termination] (not read;
unverified). See also [F. Mattern, *Algorithms for distributed termination
detection*][mattern1987termination] (not read; unverified). -/
theorem_wanted terminationDetection_guarantee
    {P Q M : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    {G : Digraph P} (π : Protocol G Q M) (active : Q → Prop) (root : P)
    (hinit : ∀ i q, q ∈ π.init i → (active q ↔ i = root))
    (hdiffusing : ∀ i q, ¬active q →
      ¬active (π.trans i q 0).1 ∧ (π.trans i q 0).2 = 0) :
    (∀ C₀ es C Cs, (overlay π active root).IsExecution C₀ es C Cs →
      Accounting C ∧ ParentTree G active root C ∧
      (∀ e D, (overlay π active root).lts.Tr C e D →
        (overlay π active root).trans e.proc (C.state e.proc) e.delivered =
          step π active root e.proc (C.state e.proc) e.delivered) ∧
      (Detected active root C → Quiescent active C)) ∧
    ∀ Cs es, (overlay π active root).IsAdmissible Cs es →
      ∀ N, Stopped π active Cs es N → ∃ K, N ≤ K ∧ ∀ n, K ≤ n →
        Detected active root (Cs n) ∧ Quiescent active (Cs n) ∧
        ∀ i, ((Cs n).state i).deficit = 0 ∧ ((Cs n).state i).parent = none

end Cslib.Distributed.AsyncMessagePassing.DijkstraScholten
