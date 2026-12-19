/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Forall2
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

/-!
# Stateful networks of middleboxes

`Network.Safe` asks about error reachability for a finite network description, not a bound
on queue lengths. `Network.Step` takes one host action or processes one packet. The two
switches in `Semantics` control the position of that packet and the resulting local state.
`Network.Step.expand` relates this convention to separate permutation and reset actions.

## References

* [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
  (arXiv v3, §§2–3)][alpernas2018stateful]
-/

@[expose] public section

namespace Cslib.Algorithms.Networking.StatefulNetwork

open Function

/-- A finite-state middlebox over a packet alphabet `P`. A row specifies the old state,
input packet and port, a list of output packets with their ports, and the new state.
The table need not be total or deterministic. Ports and states are numbered locally.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§3, Network Topology, and §3.1)][alpernas2018stateful]. -/
structure Middlebox (P : Type) where
  ports : ℕ
  states : ℕ
  initial : Fin states
  error : Fin states
  table : Finset (Fin states × (P × Fin ports) × List (P × Fin ports) × Fin states)

/-- One end of a channel: a host or a port qualified by its middlebox. -/
abbrev Endpoint {P : Type} {n : ℕ} (hosts : ℕ) (box : Fin n → Middlebox P) :=
  Fin hosts ⊕ ((m : Fin n) × Fin (box m).ports)

/-- A stateful network as finite input data. Packets belong to a fixed set of tuples over
finite field domains. Each host has its own permitted subset. Each channel is an ordered
pair of endpoints and has a reverse; a box may connect to itself.

The endpoint convention here also admits direct host-to-host links. The source lists only
host-to-box, box-to-host and box-to-box links. See `Network.Step.hostLink` for the extra case.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§2, Packets, and §3, Network Topology)][alpernas2018stateful]. -/
structure Network where
  fields : ℕ
  size : Fin fields → ℕ
  packets : Finset ((i : Fin fields) → Fin (size i))
  hosts : ℕ
  allowed : Fin hosts → Finset ↥packets
  boxes : ℕ
  box : Fin boxes → Middlebox ↥packets
  channels : Finset (Endpoint hosts box × Endpoint hosts box)
  bidirected : ∀ e ∈ channels, e.swap ∈ channels

/-- The four choices of semantics. With both flags false the queues are FIFO and each
middlebox keeps the state specified by its transition. -/
structure Semantics where
  unordered : Bool
  reverting : Bool

namespace Network

variable (N : Network)

/-- A packet of the network, shared by all its devices. -/
abbrev Packet := ↥N.packets

/-- A directed channel in the topology, with source `e.val.1` and destination `e.val.2`. -/
abbrev Channel := ↥N.channels

/-- Each box is in one of its own states. Each channel carries a finite list, head first.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§3.1)][alpernas2018stateful]. -/
structure Config where
  state : (m : Fin N.boxes) → Fin (N.box m).states
  queue : N.Channel → List N.Packet

/-- All boxes start in their respective initial states and all channels start empty.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§3.1)][alpernas2018stateful]. -/
def initial : N.Config := ⟨fun m => (N.box m).initial, fun _ => []⟩

variable {N}

/-- An error at a single middlebox suffices for a network error.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§3.1)][alpernas2018stateful]. -/
def Config.IsError (s : N.Config) : Prop := ∃ m, s.state m = (N.box m).error

/-- Append routed outputs one at a time, in list order even on a repeated channel.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§3.2, Ordered Network Transitions)][alpernas2018stateful]. -/
def emit (q : N.Channel → List N.Packet) (outputs : List (N.Packet × N.Channel)) :
    N.Channel → List N.Packet :=
  outputs.foldl (fun r x => update r x.2 (r x.2 ++ [x.1])) q

/-- A step labelled by the channel used by the host or read by the middlebox. Hosts can
send an allowed packet or take the head of an incoming queue. A box takes one packet at
its input port, applies a table row and routes each output to a channel starting at the
specified port. Removal precedes emission, including on a self-loop. Only this box changes
state. In unordered mode a box can skip a prefix, leaving it in place. In reverting mode
it can take its initial state instead of the row's target without cancelling any outputs.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§§3.2–3.3)][alpernas2018stateful]. The folded box action is derived here in `Step.expand`
from the ordered action and separate relaxations. -/
inductive Step (v : Semantics) (s : N.Config) : N.Channel → N.Config → Prop where
  | send (h : Fin N.hosts) (e : N.Channel) (p : N.Packet)
      (src : e.val.1 = .inl h) (allowed : p ∈ N.allowed h) :
      Step v s e ⟨s.state, update s.queue e (s.queue e ++ [p])⟩
  | receive (h : Fin N.hosts) (e : N.Channel) (p : N.Packet) (rest : List N.Packet)
      (dst : e.val.2 = .inl h) (read : s.queue e = p :: rest) :
      Step v s e ⟨s.state, update s.queue e rest⟩
  | process (m : Fin N.boxes) (e : N.Channel) (c : Fin (N.box m).ports) (p : N.Packet)
      (before after : List N.Packet) (out : List (N.Packet × Fin (N.box m).ports))
      (routed : List (N.Packet × N.Channel)) (target result : Fin (N.box m).states)
      (dst : e.val.2 = .inr ⟨m, c⟩) (read : s.queue e = before ++ p :: after)
      (order : before = [] ∨ v.unordered)
      (row : (s.state m, (p, c), out, target) ∈ (N.box m).table)
      (route : List.Forall₂ (fun x y => y.1 = x.1 ∧ y.2.val.1 = .inr ⟨m, x.2⟩) out routed)
      (post : result = target ∨ v.reverting ∧ result = (N.box m).initial) :
      Step v s e ⟨update s.state m result, emit (update s.queue e (before ++ after)) routed⟩

/-- A step on a channel ending at a host changes neither the middlebox states nor any
other queue. This covers direct host-to-host links in particular. Derived here. -/
theorem Step.hostLink {v : Semantics} {s t : N.Config} {e : N.Channel} (step : Step v s e t)
    {k : Fin N.hosts} (dst : e.val.2 = .inl k) :
    t.state = s.state ∧ ∀ f ≠ e, t.queue f = s.queue f := by
  cases step with
  | send | receive => exact ⟨rfl, fun _ hf => update_of_ne hf _ _⟩
  | process _ _ _ _ _ _ _ _ _ _ he => cases dst.symm.trans he

variable (N)

/-- The network transition system, with the active channel as label. -/
def lts (v : Semantics) : LTS N.Config N.Channel := ⟨Step v⟩

/-- Safety verification for a network and a choice of semantics: no finite run from the
initial configuration, including the empty run, ends in an error. This takes the negative
answer to the source's error-reachability question as safety.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§3.2, Definition 4, and §3.3)][alpernas2018stateful]. -/
def Safe (v : Semantics) : Prop :=
  ¬ ∃ t, (N.lts v).CanReach N.initial t ∧ t.IsError

variable {N}

/-- The separate-action convention: an ordinary FIFO action, an enabled permutation of
one queue or an enabled reset of one box. The same rules apply here to the broader topology.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§3.3)][alpernas2018stateful]. -/
inductive Action (v : Semantics) (s : N.Config) : N.Config → Prop where
  | fifo {e : N.Channel} {t : N.Config} (step : Step ⟨false, false⟩ s e t) : Action v s t
  | reorder (e : N.Channel) (l : List N.Packet) (enabled : v.unordered)
      (perm : (s.queue e).Perm l) : Action v s ⟨s.state, update s.queue e l⟩
  | reset (m : Fin N.boxes) (enabled : v.reverting) :
      Action v s ⟨update s.state m (N.box m).initial, s.queue⟩

/-- Every folded step expands to a run of separate actions. Derived here by moving the
chosen packet to the front, performing a FIFO step and optionally resetting the box.

Source: [K. Alpernas et al., *Abstract Interpretation of Stateful Networks*
(§§3.2–3.3)][alpernas2018stateful] for the separate actions. -/
theorem Step.expand {v : Semantics} {s t : N.Config} {e : N.Channel} (step : Step v s e t) :
    Relation.ReflTransGen (Action v) s t := by
  cases step with
  | send h e p src hp => exact .single (.fifo (.send h e p src hp))
  | receive h e p rest dst hr => exact .single (.fifo (.receive h e p rest dst hr))
  | process m e c p xs ys out routed target result dst hr order row route post =>
    let u : N.Config := ⟨s.state, update s.queue e (p :: (xs ++ ys))⟩
    have first : Relation.ReflTransGen (Action v) s u := by
      rcases order with rfl | enabled
      · simp only [List.nil_append] at hr
        simp only [u, List.nil_append, ← hr, update_eq_self]
        exact .refl
      · exact .single (.reorder e _ enabled (hr ▸ List.perm_middle))
    have next : Relation.ReflTransGen (Action v) s
        ⟨update s.state m target, emit (update s.queue e (xs ++ ys)) routed⟩ := by
      apply first.tail
      apply Action.fifo (e := e)
      simpa only [u, List.nil_append, update_idem] using
        Step.process (v := ⟨false, false⟩) (s := u) m e c p [] (xs ++ ys) out routed
          target target dst (update_self ..) (.inl rfl) row route (.inl rfl)
    rcases post with rfl | ⟨enabled, rfl⟩
    · exact next
    · simpa only [update_idem] using next.tail (.reset m enabled)

end Network

end Cslib.Algorithms.Networking.StatefulNetwork
