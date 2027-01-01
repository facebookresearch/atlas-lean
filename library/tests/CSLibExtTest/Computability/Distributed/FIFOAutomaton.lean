/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.FIFOAutomaton

/-!
# Tests for FIFO automata and their traces

The empty trace is stable; stable traces are traces; a receive from the empty queue is not a
trace; and a send followed by the receive of the same message is a stable trace when the
automaton has the two transitions, while the send alone is a trace that is not stable.
-/

public section

namespace CSLibExtTest.Computability.Distributed.FIFOAutomaton

open Cslib Cslib.Distributed.CommunicatingMachines

example {Msg : Type} [Finite Msg] (A : FIFOAutomaton.{0, 0} Msg) : [] ∈ A.stableTraces :=
  FIFOAutomaton.mem_stableTraces.2 ⟨A.init, LTS.MTr.refl⟩

example {Msg : Type} [Finite Msg] (A : FIFOAutomaton.{0, 0} Msg) : A.stableTraces ⊆ A.traces :=
  fun _ hτ =>
    let ⟨q, h⟩ := FIFOAutomaton.mem_stableTraces.1 hτ
    FIFOAutomaton.mem_traces.2 ⟨(q, []), h⟩

example {Msg : Type} [Finite Msg] (A : FIFOAutomaton.{0, 0} Msg) (a : Msg) :
    [Action.recv a] ∉ A.traces := by
  intro hτ
  obtain ⟨γ, h⟩ := FIFOAutomaton.mem_traces.1 hτ
  obtain ⟨γ', hstep, -⟩ := LTS.MTr.cons_iff.1 h
  exact List.cons_ne_nil _ _ (FIFOAutomaton.lts_tr_recv.1 hstep).2.symm

example {Msg : Type} [Finite Msg] (A : FIFOAutomaton.{0, 0} Msg) (a : Msg)
    (q q' : A.State) (h₁ : A.machine.Tr A.init (.send a) q)
    (h₂ : A.machine.Tr q (.recv a) q') : [Action.send a, Action.recv a] ∈ A.stableTraces :=
  FIFOAutomaton.mem_stableTraces.2 ⟨q', LTS.MTr.stepL (s2 := (q, [a]))
    (FIFOAutomaton.lts_tr_send.2 ⟨h₁, rfl⟩)
    (LTS.MTr.single _ (FIFOAutomaton.lts_tr_recv.2 ⟨h₂, rfl⟩))⟩

example {Msg : Type} [Finite Msg] (A : FIFOAutomaton.{0, 0} Msg) (a : Msg)
    (q : A.State) (h₁ : A.machine.Tr A.init (.send a) q) :
    [Action.send a] ∈ A.traces ∧ [Action.send a] ∉ A.stableTraces := by
  refine ⟨FIFOAutomaton.mem_traces.2
    ⟨(q, [a]), LTS.MTr.single _ (FIFOAutomaton.lts_tr_send.2 ⟨h₁, rfl⟩)⟩, ?_⟩
  intro hτ
  obtain ⟨q', h⟩ := FIFOAutomaton.mem_stableTraces.1 hτ
  have hw := (FIFOAutomaton.lts_tr_send.1 (LTS.MTr.single_invert _ _ _ _ h)).2
  simp at hw

end CSLibExtTest.Computability.Distributed.FIFOAutomaton
