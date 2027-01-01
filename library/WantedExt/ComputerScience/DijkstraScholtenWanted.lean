/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.DijkstraScholten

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
