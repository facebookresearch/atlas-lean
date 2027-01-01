/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.DeterministicChannelMachine
import Mathlib.Data.Fintype.Basic

/-!
# Deterministic channel machines: tests

For every machine, a configuration has at most one outgoing edge in the transition graph, and a
reachable configuration outside the halting state is blocking exactly when it has none.

The concrete machines have the control states `0`, …, `4`, with `0` initial and `4` halting, and
the messages `true` and `false`. They check a halting computation, an infinite one, the first-in,
first-out order, a blocking configuration for each reason (a wrong first letter, an empty channel,
no transition at all), and a halting state with an outgoing transition.
-/

namespace CSLibExtTest.Computability.Automata.DeterministicChannelMachine

open Cslib Cslib.Automata
open Cslib.Distributed.CommunicatingMachines (Action)

/-! ### Every machine -/

section General

variable {S M : Type*} [Finite S] [Finite M] {D : DeterministicChannelMachine S M}

example {c c' c'' : S × List M} {a b : Action M} (h : D.transitionGraph.Tr c a c')
    (h' : D.transitionGraph.Tr c b c'') : a = b ∧ c' = c'' := by
  obtain ⟨ht, hx⟩ := h
  obtain ⟨ht', hx'⟩ := h'
  match a, b with
  | .send m, .send n =>
    obtain ⟨hab, hs⟩ := D.eq_of_tr_send ht ht'
    cases hab
    exact ⟨rfl, Prod.ext hs.symm (hx.trans hx'.symm)⟩
  | .send m, .recv n => cases (D.eq_of_tr_send ht ht').1
  | .recv m, .send n => cases (D.eq_of_tr_send ht' ht).1
  | .recv m, .recv n =>
    obtain ⟨rfl, hw⟩ := List.cons.inj (hx.symm.trans hx')
    exact ⟨rfl, Prod.ext (D.eq_of_tr ht ht') hw⟩

example {c : S × List M} (hc : D.transitionGraph.CanReach (D.initial, []) c) (hs : c.1 ≠ D.halt) :
    D.IsBlockingConfiguration c ↔ D.transitionGraph.IsTerminal c := by
  constructor
  · rintro ⟨-, -, hr, hx⟩ a c' ⟨ht, hc'⟩
    obtain ⟨m, rfl⟩ := hr a c'.1 ht
    rcases hx with hx | ⟨n, x, hx, hn⟩
    · exact List.cons_ne_nil _ _ (hc'.symm.trans hx)
    · obtain ⟨rfl, -⟩ := List.cons.inj (hx.symm.trans hc')
      exact hn _ ht
  · intro h
    refine ⟨hc, hs, fun a s' ht => ?_, ?_⟩
    · match a with
      | .send m => exact (h (.send m) (s', c.2 ++ [m]) ⟨ht, rfl⟩).elim
      | .recv m => exact ⟨m, rfl⟩
    · rcases hx : c.2 with - | ⟨m, x⟩
      · exact .inl rfl
      · exact .inr ⟨m, x, rfl, fun s' ht => h (.recv m) (s', x) ⟨ht, hx⟩⟩

end General

/-! ### Concrete machines -/

/-- The machine with initial state `0`, halting state `4` and the listed transitions. -/
private def machine (l : List (Fin 5 × Action Bool × Fin 5))
    (h₁ : ∀ t ∈ l, ∀ u ∈ l, t.1 = u.1 → t.2.1 = u.2.1 → t.2.2 = u.2.2)
    (h₂ : ∀ t ∈ l, ∀ u ∈ l, t.1 = u.1 → ∀ m, t.2.1 = .send m → u = t) :
    DeterministicChannelMachine (Fin 5) Bool where
  initial := 0
  halt := 4
  halt_ne_initial := by decide
  control := ⟨fun s a s' => (s, a, s') ∈ l⟩
  eq_of_tr h h' := h₁ _ h _ h' rfl rfl
  eq_of_tr_send h h' := by
    have := h₂ _ h _ h' rfl _ rfl
    simp only [Prod.mk.injEq, true_and] at this
    exact this

/-- Writes `true`, then `false`, and reads them in the same order. -/
private def relay : DeterministicChannelMachine (Fin 5) Bool :=
  machine [(0, .send true, 1), (1, .send false, 2), (2, .recv true, 3), (3, .recv false, 4)]
    (by simp) (by simp)

example : relay.HasHaltingComputation := by
  refine ⟨[(0, []), (1, [true]), (2, [true, false]), (3, [false]), (4, [])],
    [.send true, .send false, .recv true, .recv false], [], ?_⟩
  refine .stepL (s := (1, [true])) ⟨?_, rfl⟩ (.stepL (s := (2, [true, false])) ⟨?_, rfl⟩
    (.stepL (s := (3, [false])) ⟨?_, rfl⟩ (.stepL (s := (4, [])) ⟨?_, rfl⟩ (.refl _)))) <;>
    simp [relay, machine]

/-- Writes `true`, then `false`, and asks for `false` first. -/
private def wrongOrder : DeterministicChannelMachine (Fin 5) Bool :=
  machine [(0, .send true, 1), (1, .send false, 2), (2, .recv false, 4)] (by simp) (by simp)

-- The channel is first-in, first-out: `true` stands in front of `false`.
private theorem wrongOrder_blocks : wrongOrder.IsBlockingConfiguration (2, [true, false]) := by
  refine ⟨⟨[.send true, .send false], .stepL (s2 := (1, [true])) ⟨?_, rfl⟩
    (.stepL (s2 := (2, [true, false])) ⟨?_, rfl⟩ .refl)⟩, by decide, ?_,
    .inr ⟨true, [false], rfl, ?_⟩⟩ <;> simp [wrongOrder, machine]

example : wrongOrder.IsBlocking := ⟨_, wrongOrder_blocks⟩

/-- Reads before anything is written. -/
private def starved : DeterministicChannelMachine (Fin 5) Bool :=
  machine [(0, .recv true, 4)] (by simp) (by simp)

-- The empty channel disables every read.
example : starved.IsBlockingConfiguration (0, []) := by
  refine ⟨.refl _ _, by decide, ?_, .inl rfl⟩
  simp [starved, machine]

/-- Has no transition. -/
private def dead : DeterministicChannelMachine (Fin 5) Bool := machine [] (by simp) (by simp)

-- With no transition at all, every transition reads.
example : dead.IsBlockingConfiguration (0, []) :=
  ⟨.refl _ _, by decide, fun _ _ h => (List.not_mem_nil h).elim, .inl rfl⟩

example : ¬ dead.HasHaltingComputation := by
  rintro ⟨_, _, x, h⟩
  generalize hc : ((dead.halt, x) : Fin 5 × List Bool) = c at h
  cases h with
  | refl => exact dead.halt_ne_initial (congrArg Prod.fst hc)
  | stepL ht _ => exact List.not_mem_nil ht.1

/-- Writes `true` forever. -/
private def loop : DeterministicChannelMachine (Fin 5) Bool :=
  machine [(0, .send true, 0)] (by simp) (by simp)

example : loop.IsInfiniteComputation ⟨fun n => (0, List.replicate n true)⟩
    ⟨fun _ => .send true⟩ :=
  ⟨rfl, fun _ => ⟨List.mem_singleton_self _, List.replicate_succ'⟩⟩

/-- Writes `true`, halts, and has a transition that leaves the halting state. -/
private def goesOn : DeterministicChannelMachine (Fin 5) Bool :=
  machine [(0, .send true, 4), (4, .recv true, 1)] (by simp) (by simp)

-- A halting computation may leave messages in the channel.
example : goesOn.IsHaltingComputation [(0, []), (4, [true])] [.send true] :=
  ⟨[true], .stepL ⟨List.mem_cons_self, rfl⟩ (.refl _)⟩

end CSLibExtTest.Computability.Automata.DeterministicChannelMachine
