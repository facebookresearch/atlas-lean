/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.DijkstraScholten
public import Mathlib.Data.Fintype.Fin

/-!
# Tests for the safety of Dijkstra–Scholten termination detection

A one-shot diffusing computation on two processes: the root, process `0`, starts active, sends
one basic message to process `1` and becomes passive; every other step leaves a process passive
and sends nothing.

* The computation satisfies the hypotheses of `terminationDetection_safety`.
* In every reachable configuration of the overlay, the root's test detects global quiescence:
  all channels are empty, the acknowledgement channels included.
* The deficit of the root counts the basic messages it has in transit, the acknowledgements in
  transit to it and its children.
-/

@[expose] public section

namespace Cslib.Distributed.AsyncMessagePassing.DijkstraScholten.Tests

open Protocol

/-- The computation network: a single edge from the root `0` to process `1`. -/
def net : Digraph (Fin 2) := ⟨fun i j => i = 0 ∧ j = 1⟩

/-- The one-shot computation: an active root sends one basic message to process `1` and becomes
passive; every other step makes the process passive and sends nothing. -/
def oneShot : Protocol net Bool Unit where
  init i := {q | q = decide (i = 0)}
  trans i q _ := if i = 0 ∧ q = true then (false, {(1, ())}) else (false, 0)
  adj_of_mem_trans i q A x hx := by
    by_cases h : i = 0 ∧ q = true
    · rw [ite_eq_left h, Multiset.mem_singleton] at hx
      subst hx
      exact ⟨h.1, rfl⟩
    · rw [ite_eq_right h] at hx
      exact absurd hx (Multiset.notMem_zero x)

/-- A process is active when its state is `true`. -/
def active (q : Bool) : Prop := q = true

/-- Initially only the root is active. -/
theorem oneShot_init (i : Fin 2) (q : Bool) (hq : q ∈ oneShot.init i) : (active q ↔ i = 0) := by
  change q = decide (i = 0) at hq
  subst hq
  simp [active]

/-- A passive process that receives nothing stays passive and sends nothing. -/
theorem oneShot_diffusing (i : Fin 2) (q : Bool) (hq : ¬active q) :
    ¬active (oneShot.trans i q 0).1 ∧ (oneShot.trans i q 0).2 = 0 := by
  have hq' : q = false := by simpa [active] using hq
  subst hq'
  simp [oneShot, active]

-- The safety theorem applies to the one-shot computation.
example : ∀ C₀ es C Cs, (overlay oneShot active 0).IsExecution C₀ es C Cs →
    Accounting C ∧ ParentTree net active 0 C ∧
    (∀ e D, (overlay oneShot active 0).lts.Tr C e D →
      (overlay oneShot active 0).trans e.proc (C.state e.proc) e.delivered =
        step oneShot active 0 e.proc (C.state e.proc) e.delivered) ∧
    (Detected active 0 C → Quiescent active C) :=
  terminationDetection_safety oneShot active 0 oneShot_init oneShot_diffusing

-- When the root is passive with zero deficit, no message of either kind is in transit.
example {C₀ C : Config (Fin 2) (State (Fin 2) Bool) (Message Unit)} {es Cs}
    (h : (overlay oneShot active 0).IsExecution C₀ es C Cs) (hd : Detected active 0 C) :
    ∀ i j, C.chan i j = 0 :=
  ((terminationDetection_safety oneShot active 0 oneShot_init oneShot_diffusing
    C₀ es C Cs h).2.2.2 hd).2

-- The root's deficit counts its basic messages in transit, the acknowledgements in transit to
-- it, and its children.
example {C₀ C : Config (Fin 2) (State (Fin 2) Bool) (Message Unit)} {es Cs}
    (h : (overlay oneShot active 0).IsExecution C₀ es C Cs) :
    (C.state 0).deficit = ∑ j, ((basicMessages (C.chan 0 j)).card + (C.chan j 0).count .ack +
      if (C.state j).parent = some 0 then 1 else 0) :=
  (terminationDetection_safety oneShot active 0 oneShot_init oneShot_diffusing
    C₀ es C Cs h).1 0

end Cslib.Distributed.AsyncMessagePassing.DijkstraScholten.Tests
