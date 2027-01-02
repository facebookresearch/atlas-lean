/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.BernoulliSumPmf
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Idealized slotted multiaccess model

Nodes share one channel in slots; a slot carries a packet exactly when one node sends in it, and
every node learns whether the slot was idle, a success or a collision. Packets arrive by Poisson
processes; a collided packet stays at its node, backlogged, and a retransmission rule decides from
the feedback, the node's state and private randomness when a node holding a packet sends. The
nodes either keep at most one packet each or are infinitely many. Slotted Aloha is the rule that
sends a new packet at once and retransmits with a fixed probability. The feedback, the two systems
and slotted Aloha in each are bundled in `idealizedSlottedMultiaccessModel`.

## References

* D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
  ("Idealized Slotted Multiaccess Model", pp. 275–277) and Section 4.2.2 (pp. 277–278)
  (not read; unverified)
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

namespace Cslib.Algorithms.Networking.SlottedMultiaccess

/-! ### Feedback -/

/-- **Feedback of a slot.** The feedback at the end of a slot: no packet was sent ($0$, idle),
exactly one was ($1$, a success), or two or more were ($e$, a collision).

Source: the feedback of the model on the repository page `idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
inductive Feedback where
  | idle
  | success
  | collision
  deriving DecidableEq

/-- **Feedback from the number of senders.** The feedback of a slot in which $n$ packets are
sent: idle for $n = 0$, a success for $n = 1$ and a collision for $n \ge 2$.

Source: the feedback of the model on the repository page `idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def feedbackOf : ℕ → Feedback
  | 0 => .idle
  | 1 => .success
  | _ + 2 => .collision

/-! ### Retransmission rules and the evolution of the system -/

/-- **Retransmission rule.** A retransmission rule with private inputs in $E$: in slot $k$, a node
holding a packet sends it when the rule, applied to $k$, the list $h$ of the feedback of the slots
$0, \dots, k - 1$ (oldest first), whether the node is backlogged, and the node's private input in
slot $k$, returns true.

A retransmission rule deciding, for each slot and each node holding a packet, from the slot, the
feedback of the earlier slots, whether the node is backlogged and a private input, is introduced
here.

Source: the retransmission of collided packets in the model on the repository page
`idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
abbrev Rule (E : Type*) := ℕ → List Feedback → Bool → E → Bool

/-- **State carried into a slot.** The state at the start of a slot, before the arrivals of the
previous slot are admitted: the nodes carrying a packet from earlier slots, the backlogged nodes
(those carrying a packet involved in a collision), and the feedback of the earlier slots, oldest
first.

Reading retransmission until reception as keeping a collided packet at its node, backlogged, until
a slot in which it is the only packet sent, is introduced here.

Source: the backlog of the model on the repository page `idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
structure State (ι : Type*) where
  /-- The nodes carrying a packet from earlier slots. -/
  hold : Finset ι
  /-- The backlogged nodes: those carrying a packet involved in a collision. -/
  back : Finset ι
  /-- The feedback of the earlier slots, oldest first. -/
  past : List Feedback

variable {ι E : Type*} [DecidableEq ι]

/-- **A set of nodes after a slot.** A set $B$ of nodes after a slot with the senders $S$: after a
collision ($|S| \ge 2$) the senders join it, and otherwise the sender, if any, leaves it, its packet
having been received.

Source: the outcome of a slot in the model on the repository page
`idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def afterSlot (B S : Finset ι) : Finset ι :=
  if 2 ≤ S.card then B ∪ S else B \ S

/-- **Arrivals offered at the start of a slot.** The raw arrivals of the previous slot, shifted by
one slot, when $A_j$ is the set of nodes with at least one arrival during slot $j$: the set $A_k$ at
the start of slot $k + 1$, and the empty set at the start of slot $0$. It records arrivals, not
occupancy: a node of $A_k$ that carries a packet into slot $k + 1$ discards its arrival, and the
nodes that newly hold a packet in slot $k + 1$ are the nodes of $A_k$ that carry none.

Starting with no packet at time $0$ is introduced here.

Source: the arrivals of the model on the repository page `idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def fresh (A : ℕ → Finset ι) : ℕ → Finset ι
  | 0 => ∅
  | k + 1 => A k

/-- **Senders from a state.** The senders in slot $k$ from a carried state and the set $F$ of nodes
with an arrival during the previous slot: the nodes holding a packet in the slot, a carried one or a
newly held one, whose rule says to send, given their private inputs. A node of $F$ that already
carries a packet keeps it and discards the arrival.

Keeping, of the packets arriving at a node during a slot, one packet exactly when the node holds no
packet after the slot, and discarding the others, is introduced here.

Source: the transmissions in a slot of the model on the repository page
`idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def senders (rule : Rule E) (k : ℕ) (s : State ι) (F : Finset ι) (e : ι → E) : Finset ι :=
  (s.hold ∪ F).filter fun i => rule k s.past (decide (i ∈ s.back)) (e i)

/-- **Evolution of the state.** The state carried into each slot, before the arrivals of the
previous slot are admitted, for the arrivals $A_j$ during slot $j$ and the private inputs $e_j$ in
slot $j$: no node carries a packet into slot $0$. In each slot, a node with an arrival during the
previous slot that carries no packet takes one, and the others keep theirs; after the slot the
sender of a success loses its packet, the senders of a collision become backlogged, unsent packets
stay held, and the feedback is recorded.

Source: the evolution of the model on the repository page `idealized-slotted-multiaccess-model.md`
in `graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def run (rule : Rule E) (A : ℕ → Finset ι) (e : ℕ → ι → E) : ℕ → State ι
  | 0 => ⟨∅, ∅, []⟩
  | k + 1 =>
    let s := run rule A e k
    let S := senders rule k s (fresh A k) (e k)
    ⟨afterSlot (s.hold ∪ fresh A k) S, afterSlot s.back S, s.past ++ [feedbackOf S.card]⟩

/-- **Senders of a slot.** The senders in slot $k$, from the state carried into slot $k$, the
arrivals of the previous slot and the private inputs of slot $k$.

Source: the transmissions in a slot of the model on the repository page
`idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def sent (rule : Rule E) (A : ℕ → Finset ι) (e : ℕ → ι → E) (k : ℕ) : Finset ι :=
  senders rule k (run rule A e k) (fresh A k) (e k)

/-- **The slotted Aloha rule.** A node holding a packet that is not backlogged sends it, and a
backlogged node sends when its private input, a coin with values $0$ and $1$, is $1$.

Realizing the retransmission decisions of slotted Aloha by coins with values $0$ and $1$,
retransmitting at $1$, is introduced here.

Source: slotted Aloha on the repository page `idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.2
(pp. 277–278) (not read; unverified). -/
def alohaRule : Rule ℕ := fun _ _ b e => if b then decide (e = 1) else true

/-! ### Arrivals -/

variable {Ω : Type*}

/-- **Arrivals during a slot.** The nodes with at least one arrival during slot $k$ for counting
processes $N_i$: those whose count increases on $(k, k + 1]$.

Counting as the arrivals during slot $k$ the increase of a counting process on $(k, k + 1]$ is
introduced here.

Source: the Poisson arrivals of the model on the repository page
`idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def arrivals [Fintype ι] (N : ι → ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) : Finset ι :=
  Finset.univ.filter fun i => N i (k : ℝ≥0) ω < N i ((k + 1 : ℕ) : ℝ≥0) ω

/-- **Arrivals with infinitely many nodes.** With infinitely many nodes, the nodes with an arrival
during slot $k$ for the counting process $N$ of all arrivals: the $j$-th packet, counted from $0$,
arrives at node $j$.

Giving the infinitely many nodes the arrival order of their packets, with one counting process for
all arrivals, is introduced here.

Source: the arrivals with infinitely many nodes of the model on the repository page
`idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def arrivalsInf (N : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) : Finset ℕ :=
  Finset.Ico (N (k : ℝ≥0) ω) (N ((k + 1 : ℕ) : ℝ≥0) ω)

/-! ### The two systems -/

section Systems

variable [MeasurableSpace Ω] [MeasurableSpace E]

/-- **System without buffering.** Under a probability measure, $S_k$ is the set of senders in slot
$k$ of the system with $m \ge 1$ nodes without buffering under a retransmission rule whose private
inputs have the law $\mu$: for each slot, list of earlier feedback and backlog flag, the set of
private inputs on which the rule sends is measurable, so that its sending probability under $\mu$ is
defined; the arrivals are independent Poisson processes of rate $r / m$ at the nodes; the private
inputs are independent of each other and of the arrivals; and, almost surely, every backlogged node
sends again in a later slot.

Describing a system by the set of senders of each slot, from which the feedback and the backlog
follow, is introduced here. Requiring measurable sending events, private inputs independent of each
other and of the arrivals, and that almost surely every backlogged node sends again in a later slot,
is introduced here.

Source: the model without buffering on the repository page `idealized-slotted-multiaccess-model.md`
in `graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def IsNoBufferingSystem (m : ℕ) (r : ℝ≥0) (μ : Measure E) (rule : Rule E)
    (S : ℕ → Ω → Finset (Fin m)) (P : Measure Ω) : Prop :=
  0 < m ∧ IsProbabilityMeasure P ∧ (∀ k h b, MeasurableSet {x | rule k h b x = true}) ∧
    ∃ (N : Fin m → ℝ≥0 → Ω → ℕ) (e : ℕ → Fin m → Ω → E),
      (∀ i, IsPoissonProcess (N i) (r / m) P) ∧ iIndepFun (fun i ω t => N i t ω) P ∧
      (∀ k i, HasLaw (e k i) μ P) ∧ iIndepFun (fun p : ℕ × Fin m => e p.1 p.2) P ∧
      IndepFun (fun ω i t => N i t ω) (fun ω k i => e k i ω) P ∧
      (∀ k ω, S k ω = sent rule (fun j => arrivals N j ω) (fun j i => e j i ω) k) ∧
      ∀ k i, ∀ᵐ ω ∂P,
        i ∈ (run rule (fun j => arrivals N j ω) (fun j i => e j i ω) k).back →
          ∃ j, k ≤ j ∧ i ∈ S j ω

/-- **System with infinitely many nodes.** Under a probability measure, $S_k$ is the set of senders
in slot $k$ of the system with infinitely many nodes under a retransmission rule whose private
inputs have the law $\mu$: for each slot, list of earlier feedback and backlog flag, the set of
private inputs on which the rule sends is measurable, so that its sending probability under $\mu$ is
defined; a Poisson arrival process of rate $r$ for all packets, each at a new node; private inputs
independent of each other and of the arrivals; and, almost surely, every backlogged node sends again
in a later slot.

Describing a system by the set of senders of each slot is introduced here. Requiring measurable
sending events, private inputs independent of each other and of the arrivals, and that almost surely
every backlogged node sends again in a later slot, is introduced here.

Source: the model with infinitely many nodes on the repository page
`idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) (not read; unverified). -/
def IsInfiniteNodesSystem (r : ℝ≥0) (μ : Measure E) (rule : Rule E) (S : ℕ → Ω → Finset ℕ)
    (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ k h b, MeasurableSet {x | rule k h b x = true}) ∧
    ∃ (N : ℝ≥0 → Ω → ℕ) (e : ℕ → ℕ → Ω → E),
      IsPoissonProcess N r P ∧ (∀ k j, HasLaw (e k j) μ P) ∧
      iIndepFun (fun p : ℕ × ℕ => e p.1 p.2) P ∧
      IndepFun (fun ω t => N t ω) (fun ω k j => e k j ω) P ∧
      (∀ k ω, S k ω = sent rule (fun j => arrivalsInf N j ω) (fun j i => e j i ω) k) ∧
      ∀ k i, ∀ᵐ ω ∂P,
        i ∈ (run rule (fun j => arrivalsInf N j ω) (fun j i => e j i ω) k).back →
          ∃ j, k ≤ j ∧ i ∈ S j ω

/-- **Slotted Aloha without buffering.** Slotted Aloha with $m$ nodes without buffering and
retransmission probability $q > 0$: the slotted Aloha rule with coins of the Bernoulli law of
parameter $q$ on $\{0, 1\}$.

Source: slotted Aloha in the model without buffering on the repository page
`idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) and Section 4.2.2 (pp. 277–278)
(not read; unverified). -/
def IsNoBufferingAloha (m : ℕ) (r : ℝ≥0) (q : I) (S : ℕ → Ω → Finset (Fin m)) (P : Measure Ω) :
    Prop :=
  0 < (q : ℝ) ∧ IsNoBufferingSystem m r (bernoulliMeasure 1 0 q) alohaRule S P

/-- **Slotted Aloha with infinitely many nodes.** Slotted Aloha with infinitely many nodes and
retransmission probability $q > 0$: the slotted Aloha rule with coins of the Bernoulli law of
parameter $q$ on $\{0, 1\}$.

Source: slotted Aloha in the model with infinitely many nodes on the repository page
`idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) and Section 4.2.2 (pp. 277–278)
(not read; unverified). -/
def IsInfiniteNodesAloha (r : ℝ≥0) (q : I) (S : ℕ → Ω → Finset ℕ) (P : Measure Ω) : Prop :=
  0 < (q : ℝ) ∧ IsInfiniteNodesSystem r (bernoulliMeasure 1 0 q) alohaRule S P

end Systems

/-! ### The page's notion -/

/-- **Idealized slotted multiaccess model.** Packets need one time unit, a slot; slot $k$ is the
interval $[k, k + 1)$. If two or more nodes send in a slot there is a collision and no packet is
received; if exactly one node sends, its packet is received. At the end of each slot every node
learns whether $0$ packets, $1$ packet or more than one packet ($e$) were sent, the first component.
Every packet involved in a collision is retransmitted in some later slot until it is received, and
a node holding such a packet is backlogged.

The second component holds of $m$, the overall arrival rate $\lambda$, a law $\mu$, a
retransmission rule, a process $S$ and a probability measure when $S_k$ is the set of senders in
slot $k$ of the system with $m \ge 1$ nodes without buffering under that rule: packets arrive at the
nodes by independent Poisson processes of rate $\lambda / m$, a node discards new packets while its
packet is waiting or colliding, and in each slot a node holding a packet sends it when the rule,
applied to the slot, the feedback of the earlier slots, whether the node is backlogged and the
node's private input, says so; the private inputs are independent with law $\mu$, and the set of
private inputs on which the rule sends is measurable for each slot, feedback and backlog. The third
component is the same with infinitely many nodes, where every new packet arrives at a new node.
Under slotted Aloha, each unbacklogged node sends a newly arrived packet in the first slot after its
arrival, and each backlogged node retransmits in each later slot independently with a fixed
probability $q_r \in (0, 1]$; the fourth and fifth components are slotted Aloha in the two systems.

Describing a system by the set of senders of each slot, from which the feedback and the backlog
follow, is introduced here. Counting as the arrivals during slot $k$ the increase of a counting
process on $(k, k + 1]$, and starting with no packet at time $0$, is introduced here. Keeping, of
the packets arriving at a node during a slot, one packet exactly when the node holds no packet
after the slot, and discarding the others, is introduced here. Giving the infinitely many nodes the
arrival order of their packets, with one Poisson process of rate $\lambda$ for all arrivals, is
introduced here. A retransmission rule deciding, for each slot and each node holding a packet, from
the slot, the feedback of the earlier slots, whether the node is backlogged and a private input,
with private inputs independent of each other and of the arrivals, is introduced here; a rule that
sends with a probability computed from the feedback of the earlier slots, such as one over an
estimate of the backlog updated after each slot, is such a rule, sending when a private input
uniform on $[0, 1]$ is below that probability. Reading retransmission until reception as keeping
a collided packet at its node, backlogged, until a slot in which it is the only packet sent, and
requiring that almost surely every backlogged node sends again in a later slot, is introduced here.
Realizing the retransmission decisions of slotted Aloha by coins with values $0$ and $1$,
retransmitting at $1$, is introduced here. Requiring measurable sending events, so that each
decision has a probability under $\mu$, is introduced here.

Source: as defined on the repository page `idealized-slotted-multiaccess-model.md` in
`graph/roadmap/ComputerScience/computer-systems/slotted-aloha-random-access/`, which credits
D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Section 4.2.1
("Idealized Slotted Multiaccess Model", pp. 275–277) and Section 4.2.2 (pp. 277–278)
(not read; unverified). -/
def idealizedSlottedMultiaccessModel (Ω : Type*) [MeasurableSpace Ω] (E : Type*)
    [MeasurableSpace E] :
    (ℕ → Feedback) ×
      ((m : ℕ) → ℝ≥0 → Measure E → Rule E → (ℕ → Ω → Finset (Fin m)) → Measure Ω → Prop) ×
      (ℝ≥0 → Measure E → Rule E → (ℕ → Ω → Finset ℕ) → Measure Ω → Prop) ×
      ((m : ℕ) → ℝ≥0 → I → (ℕ → Ω → Finset (Fin m)) → Measure Ω → Prop) ×
      (ℝ≥0 → I → (ℕ → Ω → Finset ℕ) → Measure Ω → Prop) :=
  (feedbackOf, IsNoBufferingSystem, IsInfiniteNodesSystem, IsNoBufferingAloha,
    IsInfiniteNodesAloha)

/-! ### Characterisation lemmas -/

/-- **Components of the idealized slotted multiaccess model.** The model consists of the feedback of
a slot, the system without buffering and the system with infinitely many nodes under a
retransmission rule, and slotted Aloha in each.

Source: derived here. -/
theorem idealizedSlottedMultiaccessModel_eq (Ω : Type*) [MeasurableSpace Ω] (E : Type*)
    [MeasurableSpace E] :
    idealizedSlottedMultiaccessModel Ω E =
      (feedbackOf, IsNoBufferingSystem, IsInfiniteNodesSystem, IsNoBufferingAloha,
        IsInfiniteNodesAloha) := by
  unfold idealizedSlottedMultiaccessModel; rfl

/-- **Feedback by cases.** A slot with no packet is idle, a slot with one packet is a success,
and a slot with $n + 2$ packets is a collision.

Source: derived here. -/
@[simp] theorem feedbackOf_eqns :
    feedbackOf 0 = .idle ∧ feedbackOf 1 = .success ∧ ∀ n, feedbackOf (n + 2) = .collision := by
  refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp only [feedbackOf]

/-- **Updating a set of nodes after a slot.** After a slot with two or more senders, the senders
join the set; otherwise the sender, if any, leaves it.

Source: derived here. -/
theorem afterSlot_eq (B S : Finset ι) :
    afterSlot B S = if 2 ≤ S.card then B ∪ S else B \ S := by
  unfold afterSlot; rfl

omit [DecidableEq ι] in
/-- **Offered arrivals by slot.** No arrivals are offered at the start of slot $0$, and the arrivals
offered at the start of slot $k + 1$ are the nodes with an arrival during slot $k$, whether or not
they carry a packet into slot $k + 1$.

Source: derived here. -/
@[simp] theorem fresh_eqns (A : ℕ → Finset ι) :
    fresh A 0 = ∅ ∧ ∀ k, fresh A (k + 1) = A k := by
  refine ⟨?_, fun _ => ?_⟩ <;> simp only [fresh]

/-- **Which nodes send from a given state.** The senders are the nodes holding a packet, old or new,
whose rule says to send.

Source: derived here. -/
theorem senders_eq (rule : Rule E) (k : ℕ) (s : State ι) (F : Finset ι) (e : ι → E) :
    senders rule k s F e =
      (s.hold ∪ F).filter fun i => rule k s.past (decide (i ∈ s.back)) (e i) := by
  unfold senders; rfl

/-- **The state by slot.** No node carries a packet into slot $0$, and the state carried into slot
$k + 1$ follows from the state carried into slot $k$ by admitting the arrivals of the previous slot,
a node without a packet taking one, and then applying the outcome of slot $k$: the sender of a
success loses its packet, the senders of a collision become backlogged, unsent packets stay held,
and the feedback is recorded.

Source: derived here. -/
theorem run_eqns (rule : Rule E) (A : ℕ → Finset ι) (e : ℕ → ι → E) :
    run rule A e 0 = ⟨∅, ∅, []⟩ ∧ ∀ k, run rule A e (k + 1) =
      ⟨afterSlot ((run rule A e k).hold ∪ fresh A k) (sent rule A e k),
        afterSlot (run rule A e k).back (sent rule A e k),
        (run rule A e k).past ++ [feedbackOf (sent rule A e k).card]⟩ := by
  refine ⟨?_, fun _ => ?_⟩
  · simp only [run]
  · simp only [run, sent]

/-- **Senders by slot.** The senders in slot $k$ are those of the state carried into slot $k$, with
the arrivals of the previous slot and the private inputs of slot $k$.

Source: derived here. -/
theorem sent_eq (rule : Rule E) (A : ℕ → Finset ι) (e : ℕ → ι → E) (k : ℕ) :
    sent rule A e k = senders rule k (run rule A e k) (fresh A k) (e k) := by
  unfold sent; rfl

omit [DecidableEq ι] in
/-- **The slotted Aloha rule by cases.** A holder that is not backlogged sends, and a backlogged
node sends when its coin is $1$.

Source: derived here. -/
theorem alohaRule_eq (k : ℕ) (h : List Feedback) (b : Bool) (e : ℕ) :
    alohaRule k h b e = if b then decide (e = 1) else true := by
  unfold alohaRule; rfl

private theorem senders_alohaRule_mem (k : ℕ) (s : State ι) (hs : s.hold = s.back)
    (F : Finset ι) (e : ι → ℕ) (i : ι) :
    i ∈ senders alohaRule k s F e ↔ i ∈ F \ s.back ∪ s.back.filter fun i => e i = 1 := by
  simp only [senders, alohaRule, hs, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
  by_cases hi : i ∈ s.back <;> simp [hi]

private theorem senders_alohaRule (k : ℕ) (s : State ι) (hs : s.hold = s.back) (F : Finset ι)
    (e : ι → ℕ) : senders alohaRule k s F e = F \ s.back ∪ s.back.filter fun i => e i = 1 :=
  Finset.ext (senders_alohaRule_mem k s hs F e)

private theorem hold_run_alohaRule (A : ℕ → Finset ι) (c : ℕ → ι → ℕ) :
    ∀ k, (run alohaRule A c k).hold = (run alohaRule A c k).back
  | 0 => by simp only [(run_eqns alohaRule A c).1]
  | k + 1 => by
    have ih := hold_run_alohaRule A c k
    rw [(run_eqns alohaRule A c).2, sent_eq, senders_alohaRule k _ ih, ih, afterSlot_eq,
      afterSlot_eq]
    split_ifs <;>
      · ext i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
        tauto

/-- **Slotted Aloha in the model.** Under the slotted Aloha rule, the nodes holding a packet in the
state carried into each slot are the backlogged ones, and the senders are the nodes with an arrival
during the previous slot that are not backlogged, which newly hold a packet, and the backlogged
nodes whose coin is $1$.

Source: derived here. -/
theorem run_alohaRule (A : ℕ → Finset ι) (c : ℕ → ι → ℕ) (k : ℕ) :
    (run alohaRule A c k).hold = (run alohaRule A c k).back ∧
      sent alohaRule A c k = fresh A k \ (run alohaRule A c k).back ∪
        (run alohaRule A c k).back.filter fun i => c k i = 1 :=
  ⟨hold_run_alohaRule A c k, by rw [sent_eq, senders_alohaRule k _ (hold_run_alohaRule A c k)]⟩

omit [DecidableEq ι] in
/-- **Membership in the arrivals of a slot.** A node has an arrival during slot $k$ exactly when its
count increases from time $k$ to time $k + 1$.

Source: derived here. -/
theorem mem_arrivals_iff [Fintype ι] (N : ι → ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) (i : ι) :
    i ∈ arrivals N k ω ↔ N i (k : ℝ≥0) ω < N i ((k + 1 : ℕ) : ℝ≥0) ω := by
  unfold arrivals; simp

/-- **The arrivals of a slot with infinitely many nodes.** The nodes with an arrival during slot $k$
are the numbers from the count at time $k$ up to, but excluding, the count at time $k + 1$.

Source: derived here. -/
theorem arrivalsInf_eq (N : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) :
    arrivalsInf N k ω = Finset.Ico (N (k : ℝ≥0) ω) (N ((k + 1 : ℕ) : ℝ≥0) ω) := by
  unfold arrivalsInf; rfl

section Systems

variable [MeasurableSpace Ω] [MeasurableSpace E]

/-- **Characterisation of the system without buffering.** A process is the senders process of the
system with $m$ nodes without buffering under a rule whose private inputs have the law $\mu$ exactly
when $m$ is positive, the measure is a probability measure, the set of private inputs on which the
rule sends is measurable for each slot, list of earlier feedback and backlog flag, and the process
is the senders of the rule for some independent Poisson arrival processes of rate $r / m$ and some
independent private inputs of law $\mu$, independent of the arrivals, such that almost surely every
backlogged node sends again in a later slot.

Source: derived here. -/
theorem isNoBufferingSystem_iff (m : ℕ) (r : ℝ≥0) (μ : Measure E) (rule : Rule E)
    (S : ℕ → Ω → Finset (Fin m)) (P : Measure Ω) :
    IsNoBufferingSystem m r μ rule S P ↔ 0 < m ∧ IsProbabilityMeasure P ∧
      (∀ k h b, MeasurableSet {x | rule k h b x = true}) ∧
      ∃ (N : Fin m → ℝ≥0 → Ω → ℕ) (e : ℕ → Fin m → Ω → E),
        (∀ i, IsPoissonProcess (N i) (r / m) P) ∧ iIndepFun (fun i ω t => N i t ω) P ∧
        (∀ k i, HasLaw (e k i) μ P) ∧ iIndepFun (fun p : ℕ × Fin m => e p.1 p.2) P ∧
        IndepFun (fun ω i t => N i t ω) (fun ω k i => e k i ω) P ∧
        (∀ k ω, S k ω = sent rule (fun j => arrivals N j ω) (fun j i => e j i ω) k) ∧
        ∀ k i, ∀ᵐ ω ∂P,
          i ∈ (run rule (fun j => arrivals N j ω) (fun j i => e j i ω) k).back →
            ∃ j, k ≤ j ∧ i ∈ S j ω := by
  unfold IsNoBufferingSystem; exact Iff.rfl

/-- **Characterisation of the system with infinitely many nodes.** A process is the senders process
of the system with infinitely many nodes under a rule whose private inputs have the law $\mu$
exactly when the measure is a probability measure, the set of private inputs on which the rule sends
is measurable for each slot, list of earlier feedback and backlog flag, and the process is the
senders of the rule for some Poisson arrival process of rate $r$, the $j$-th packet arriving at node
$j$, and some independent private inputs of law $\mu$, independent of the arrivals, such that almost
surely every backlogged node sends again in a later slot.

Source: derived here. -/
theorem isInfiniteNodesSystem_iff (r : ℝ≥0) (μ : Measure E) (rule : Rule E)
    (S : ℕ → Ω → Finset ℕ) (P : Measure Ω) :
    IsInfiniteNodesSystem r μ rule S P ↔ IsProbabilityMeasure P ∧
      (∀ k h b, MeasurableSet {x | rule k h b x = true}) ∧
      ∃ (N : ℝ≥0 → Ω → ℕ) (e : ℕ → ℕ → Ω → E),
        IsPoissonProcess N r P ∧ (∀ k j, HasLaw (e k j) μ P) ∧
        iIndepFun (fun p : ℕ × ℕ => e p.1 p.2) P ∧
        IndepFun (fun ω t => N t ω) (fun ω k j => e k j ω) P ∧
        (∀ k ω, S k ω = sent rule (fun j => arrivalsInf N j ω) (fun j i => e j i ω) k) ∧
        ∀ k i, ∀ᵐ ω ∂P,
          i ∈ (run rule (fun j => arrivalsInf N j ω) (fun j i => e j i ω) k).back →
            ∃ j, k ≤ j ∧ i ∈ S j ω := by
  unfold IsInfiniteNodesSystem; exact Iff.rfl

omit [MeasurableSpace E] in
/-- **Slotted Aloha without buffering as an instance of the model.** A process is the senders
process of slotted Aloha with $m$ nodes without buffering and retransmission probability $q$ exactly
when $q > 0$ and the process is the senders process of the system without buffering under the
slotted Aloha rule with coins of the Bernoulli law of parameter $q$ on $\{0, 1\}$.

Source: derived here. -/
theorem isNoBufferingAloha_iff (m : ℕ) (r : ℝ≥0) (q : I) (S : ℕ → Ω → Finset (Fin m))
    (P : Measure Ω) :
    IsNoBufferingAloha m r q S P ↔
      0 < (q : ℝ) ∧ IsNoBufferingSystem m r (bernoulliMeasure 1 0 q) alohaRule S P := by
  unfold IsNoBufferingAloha; exact Iff.rfl

omit [MeasurableSpace E] in
/-- **Slotted Aloha with infinitely many nodes as an instance of the model.** A process is the
senders process of slotted Aloha with infinitely many nodes and retransmission probability $q$
exactly when $q > 0$ and the process is the senders process of the system with infinitely many nodes
under the slotted Aloha rule with coins of the Bernoulli law of parameter $q$ on $\{0, 1\}$.

Source: derived here. -/
theorem isInfiniteNodesAloha_iff (r : ℝ≥0) (q : I) (S : ℕ → Ω → Finset ℕ) (P : Measure Ω) :
    IsInfiniteNodesAloha r q S P ↔
      0 < (q : ℝ) ∧ IsInfiniteNodesSystem r (bernoulliMeasure 1 0 q) alohaRule S P := by
  unfold IsInfiniteNodesAloha; exact Iff.rfl

omit [MeasurableSpace E] in
/-- **Slotted Aloha's coins are Bernoulli random variables.** A coin $X$ with values in the
natural numbers has the Bernoulli law of parameter $q$ on $\{0, 1\}$ exactly when it is a
Bernoulli random variable with parameter $q$.

Source: derived here. -/
theorem hasLaw_bernoulliMeasure_iff_isBernoulliRV (X : Ω → ℕ) (q : I) (P : Measure Ω) :
    HasLaw X (bernoulliMeasure 1 0 q) P ↔ IsBernoulliRV X P q :=
  ⟨fun h => ⟨q.2, h⟩, fun ⟨_, h⟩ => h⟩

end Systems

end Cslib.Algorithms.Networking.SlottedMultiaccess
