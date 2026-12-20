/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.ChangRobertsMessageComplexity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the message complexity of Chang–Roberts leader election

The ring of three processes with identifiers `1, 3, 2` of the Chang–Roberts tests.

* The messages of processes `0, 1, 2` travel `1, 3, 2` links, so `∑ j, hops ids j = 6`, the
  largest value `3 · 4 / 2`: along the ring, the identifiers `3, 2, 1` decrease from process `1`.
* The election run `1, 2, 0, 0, 1, 1` has `6` deliveries, empties every channel and forwards `3`
  messages, so `3 + 3 = 6` messages are sent.
* With the identifiers `1, 2, 3`, which increase along the ring, the sum is `1 + 1 + 3 = 5`, the
  best case `2 · 3 - 1` of Chang and Roberts.
* Over the six arrangements of `1, 3, 2` the sums add up to `33 = 3 · 3! · (1 + 1/2 + 1/3)`, and
  over the two that keep `1` at process `0`, one for each cyclic arrangement, to
  `11 = 3 · 2! · (1 + 1/2 + 1/3)`.
-/

@[expose] public section

namespace Cslib.Distributed.ChangRoberts.MessageComplexityTests

/-- The identifiers. -/
def ids : Fin 3 → ℕ := ![1, 3, 2]

/-- The election run. -/
def schedule : List (Fin 3) := [1, 2, 0, 0, 1, 1]

example : (hops ids 0, hops ids 1, hops ids 2) = (1, 3, 2) := by decide

example : ∑ j, hops ids j = 3 * 4 / 2 := by decide

example : (run ids initial schedule).map (fun s => (s.chan 0, s.chan 1, s.chan 2)) =
    some ([], [], []) := by
  decide

example : sent ids initial schedule = 3 := by decide

example : ∑ j, hops (![1, 2, 3] : Fin 3 → ℕ) j = 2 * 3 - 1 := by decide

example : ∑ σ : Equiv.Perm (Fin 3), ∑ j, hops (ids ∘ σ) j = 33 := by decide

example : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 = 0),
    ∑ j, hops (ids ∘ σ) j = 11 := by
  decide

/-- The theorem on the election run: its `6` deliveries are `∑ j, hops ids j`, and the `3`
initial messages and the `3` forwarded ones are the messages sent. -/
example : schedule.length = ∑ j, hops ids j ∧
    2 + 1 + sent ids initial schedule = ∑ j, hops ids j := by
  cases h : run ids initial schedule with
  | none =>
      have : (run ids initial schedule).isSome = true := by decide
      rw [h] at this
      exact absurd this (by decide)
  | some t =>
      have hm := run_eq_some_iff.mp h
      have hempty : ∀ k, t.chan k = [] := by
        have : (run ids initial schedule).map (fun s => (s.chan 0, s.chan 1, s.chan 2)) =
            some ([], [], []) := by decide
        rw [h] at this
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨h0, h1, h2⟩ := this
        intro k
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
      obtain ⟨-, -, -, h3, -⟩ := changRoberts_message_complexity ids
      exact ⟨((h3 _ _ hm).1).mp hempty, (h3 _ _ hm).2 hempty⟩

end Cslib.Distributed.ChangRoberts.MessageComplexityTests
