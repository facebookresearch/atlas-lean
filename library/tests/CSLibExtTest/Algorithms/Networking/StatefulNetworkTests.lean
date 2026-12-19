/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.StatefulNetwork

/-! # Tests for packet processing, queue order and safety -/

namespace Cslib.Algorithms.Networking.StatefulNetwork.Tests

open Network Function

abbrev alphabet : Finset (Fin 1 → Fin 2) := {fun _ => 0, fun _ => 1}

def a : ↥alphabet := ⟨fun _ => 0, by decide⟩
def b : ↥alphabet := ⟨fun _ => 1, by decide⟩

local instance instDecidableEqPacket : DecidableEq ↥alphabet := inferInstance

-- Only b triggers a transition. At the second port it produces two outputs in order.
abbrev device : Middlebox ↥alphabet where
  ports := 2
  states := 2
  initial := 0
  error := 1
  table := {(0, (b, 0), [(a, 0)], 1), (0, (b, 1), [(b, 1), (a, 1)], 1)}

abbrev socket (c : Fin 2) : Endpoint 1 (fun _ : Fin 2 => device) := .inr ⟨0, c⟩

-- The second box is isolated. The first has a host connection and a self-loop.
abbrev net : Network where
  fields := 1
  size := fun _ => 2
  packets := alphabet
  hosts := 1
  allowed := fun _ => {b}
  boxes := 2
  box := fun _ => device
  channels := {(.inl 0, socket 0), (socket 0, .inl 0), (socket 1, socket 1)}
  bidirected := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl | rfl) <;> simp

def input : net.Channel := ⟨(.inl 0, socket 0), by decide⟩
def output : net.Channel := ⟨(socket 0, .inl 0), by decide⟩
def loop : net.Channel := ⟨(socket 1, socket 1), by decide⟩

def queued (e : net.Channel) (l : List net.Packet) : net.Config :=
  ⟨net.initial.state, update net.initial.queue e l⟩

def failed : net.Config := ⟨update net.initial.state 0 1,
  update (update (queued input [b]).queue input []) output [a]⟩

example : a ∉ net.allowed 0 := by decide

-- The send followed by a table lookup witnesses non-safety even when reset is allowed.
example (v : Semantics) : ¬ net.Safe v := by
  intro safe
  refine safe ⟨failed, ⟨[input, input], .stepL (s2 := queued input [b]) ?_
    (.stepL (s2 := failed) ?_ .refl)⟩, ⟨0, rfl⟩⟩
  · exact Step.send 0 input b rfl (by decide)
  · exact Step.process 0 input 0 b [] [] [(a, 0)] [(a, output)] 1 1 rfl rfl (.inl rfl)
      (by decide) (.cons ⟨rfl, rfl⟩ .nil) (.inl rfl)

example : failed.state 1 = net.initial.state 1 := rfl

-- No packet can enter the empty network if the host has no permission to send.
abbrev quiet : Network := { net with allowed := fun _ => ∅ }

example (v : Semantics) : quiet.Safe v := by
  rintro ⟨t, ⟨labels, run⟩, err⟩
  cases run with
  | refl =>
    obtain ⟨m, hm⟩ := err
    exact (show (0 : Fin 2) ≠ 1 by decide) hm
  | stepL step _ =>
    cases step with
    | send _ _ _ _ hp => exact Finset.notMem_empty _ hp
    | receive _ _ _ _ _ hr => cases hr
    | process _ _ _ _ xs _ _ _ _ _ _ hr => cases xs <;> cases hr

-- Host reception always removes the head, including in unordered mode.
example : Step ⟨true, false⟩ (queued output [a, b]) output (queued output [b]) := by
  simpa only [queued, update_idem] using
    Step.receive (v := ⟨true, false⟩) (s := queued output [a, b]) 0 output a [b] rfl rfl

-- A box cannot process the blocked self-loop in either FIFO mode.
example (reset : Bool) (t : net.Config) :
    ¬ Step ⟨false, reset⟩ (queued loop [a, b, a]) loop t := by
  intro step
  cases step with
  | send _ _ _ src => cases src
  | receive _ _ _ _ dst => cases dst
  | process m _ c p xs ys out routed target result dst hr order row =>
    rcases order with rfl | h
    · have hp : a = p := (List.cons.inj (show a :: [b, a] = p :: ys from hr)).1
      subst p
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at row
      rcases row with h | h <;> exact (show a ≠ b by decide) h.2.1.1
    · cases h

-- Remove the interior b, then append b and a to the same channel. Reset keeps the outputs.
example : Step ⟨true, true⟩ (queued loop [a, b, a]) loop (queued loop [a, a, b, a]) := by
  have step := Step.process (v := ⟨true, true⟩) (s := queued loop [a, b, a]) 0 loop 1 b [a] [a]
    [(b, 1), (a, 1)] [(b, loop), (a, loop)] 1 0 rfl rfl (.inr rfl) (by decide)
    (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (.inr ⟨rfl, rfl⟩)
  simpa only [queued, emit, List.foldl_cons, List.foldl_nil, update_self, update_idem,
    List.cons_append, List.nil_append, show (0 : Fin 2) = net.initial.state 0 from rfl,
    update_eq_self] using step

end Cslib.Algorithms.Networking.StatefulNetwork.Tests
