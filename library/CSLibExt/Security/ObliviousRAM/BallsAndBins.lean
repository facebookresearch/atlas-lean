/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.ObliviousRAM
public import Mathlib.Data.PNat.Defs

/-!
# Legal plays in the balls-and-bins game

For positive integers `m` and `b`, the game has `m` balls, `m` cells and room to hold `b`
balls. Both balls and cells use `Fin m`, with index `i` representing label `i + 1`.
A play records one message per probe. Its `RAMRun.accessPattern` is the probe trace;
`Play.hiddenActions` gives the corresponding choices. `IsLegalPlay` checks the moves in order.
-/

@[expose] public section

namespace Cslib.Security.ObliviousRAM.BallsAndBins

/-- For `m` positive, the choice at a probe is to take, place one of the `m` balls, or
leave everything unchanged. Only a placement names a ball. -/
inductive HiddenAction (m : ℕ+) where
  | take
  | place (ball : Fin m)
  | idle

/-- A candidate play with `m` balls and cells, for `m` positive. Each message pairs a
hidden action with a cell. The value and output types are singletons, so the run carries
no other information. Its access pattern lists all probed cells in order, including repeats. -/
abbrev Play (m : ℕ+) := RAMRun (HiddenAction m) (Fin m) Unit Unit

variable {m : ℕ+}

/-- For a candidate play on `m` cells with `m` positive, record each take, placement
(including its ball) or idle probe in order, omitting the cells. -/
def Play.hiddenActions (p : Play m) : List (HiddenAction m) :=
  p.messages.map Prod.fst

/-- For `m` positive, the contents of the `m` cells (at most one ball each) and the set of
balls in hand. The type itself does not require reachability from the initial state. -/
structure Configuration (m : ℕ+) where
  cells : Fin m → Option (Fin m)
  held : Finset (Fin m)

/-- For positive size `m` and capacity `b`, apply one probe to a configuration, returning
`none` for an illegal move. With fewer than `b` balls in hand, a take moves the occupant of
a nonempty cell into the hand. A placement moves the specified ball from the hand into an
empty cell. An idle probe always leaves the configuration unchanged. -/
def step (b : ℕ+) (s : Configuration m) : HiddenAction m × Fin m × Unit → Option (Configuration m)
  | (.take, i, _) => do
    let ball ← s.cells i
    guard (s.held.card < (b : ℕ))
    return ⟨Function.update s.cells i none, insert ball s.held⟩
  | (.place ball, i, _) => do
    guard (s.cells i = none ∧ ball ∈ s.held)
    return ⟨Function.update s.cells i (some ball), s.held.erase ball⟩
  | (.idle, _, _) => some s

/-- Replay a candidate play with positive size `m` and capacity `b`, starting with ball `i`
in cell `i` for all `i` and no balls in hand. Return the final state, or `none` as soon as a
probe is illegal. -/
def Play.replay (p : Play m) (b : ℕ+) : Option (Configuration m) :=
  p.messages.foldlM (step b) ⟨some, ∅⟩

/-- **Legal plays and probe traces in the balls-and-bins game.** For positive integers `m`
and `b`, index `m` distinct balls and `m` single-ball cells by `Fin m` (index `i` represents
label `i + 1`). Initially each ball occupies its own cell and the hand is empty. A finite
play `p` is legal exactly when every probe follows these rules in sequence: take the cell's
occupant if the hand holds fewer than `b` balls, move a specified held ball into an empty
cell, or do nothing. The probe trace `p.accessPattern` and hidden choices `p.hiddenActions`
record the cell and action of every probe in order. Only placements record a ball index.

Source: the ATLAS roadmap page *Legal plays and probe traces in the balls-and-bins game*,
which cites O. Goldreich and R. Ostrovsky, *Software Protection and Simulation on Oblivious
RAMs*, Journal of the ACM 43(3) (1996), doi:10.1145/233551.233553, §6, proof of Theorem 6,
authors' copy pp. 38–39 (not read; unverified). -/
def IsLegalPlay (b : ℕ+) (p : Play m) : Prop := (p.replay b).isSome

end Cslib.Security.ObliviousRAM.BallsAndBins
