/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.IO

/-!
# From a checked symbolic period to an unbounded execution

A finite period suffices for arbitrary input streams when the final symbolic state is
the initial state with aged variables, and the modifier stream shifts by the same period.

## References

* [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*, `gol_circuitScript.sml`,
  `io_steps_add`][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife

/-- Concatenation of finite executions, preserving the absolute generation number. -/
theorem ioSteps_add (k l : ℕ) (c : Modifiers) (n : ℕ) (s t : State) :
    ioSteps (k + l) c n s t ↔
      ∃ u, ioSteps k c n s u ∧ ioSteps l c (n + k) u t := by
  induction k generalizing n s with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, ioSteps_succ]
    constructor
    · rintro ⟨v, hv, hvt⟩
      obtain ⟨u, hvu, hut⟩ := (ih (n + 1) v).mp hvt
      exact ⟨u, ⟨v, hv, hvu⟩, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hut⟩
    · rintro ⟨u, ⟨v, hv, hvu⟩, hut⟩
      refine ⟨v, hv, (ih (n + 1) v).mpr ⟨u, hvu, ?_⟩⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hut

/-- An execution starting at `n` is an execution of the shifted interface starting at zero. -/
theorem ioSteps_shift (k : ℕ) (c : Modifiers) (n : ℕ) (s t : State) :
    ioSteps k c n s t ↔ ioSteps k (fun j => c (j + n)) 0 s t := by
  induction k generalizing c n s with
  | zero => rfl
  | succ k ih =>
    simp only [ioSteps_succ, Nat.zero_add]
    constructor
    · rintro ⟨u, hu, hut⟩
      refine ⟨u, hu, ?_⟩
      rw [ih] at hut ⊢
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hut
    · rintro ⟨u, hu, hut⟩
      refine ⟨u, hu, ?_⟩
      rw [ih] at hut ⊢
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hut

/-- Every shorter prefix of a valid finite execution exists. -/
theorem ioSteps_prefix {k l : ℕ} {c : Modifiers} {n : ℕ} {s t : State}
    (hkl : k ≤ l) (h : ioSteps l c n s t) : ∃ u, ioSteps k c n s u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  obtain ⟨u, hu, _⟩ := (ioSteps_add k d c n s t).mp h
  exact ⟨u, hu⟩

/-- A checked period with a shifted environment produces every finite execution prefix.
The environment type may contain arbitrary infinite streams.

Derived here from finite execution concatenation and prefix restriction. The upstream
`gol_circuitScript.sml` provides the execution definitions and context; no named HOL
period theorem is claimed as the source of this abstract result. -/
theorem Run.of_period {Environment : Type*} {c : Environment → Modifiers}
    {s : Environment → State} {advance : Environment → Environment} {period : ℕ}
    (hp : 0 < period)
    (hshift : ∀ e n, c (advance e) n = c e (n + period))
    (hperiod : ∀ e, ioSteps period (c e) 0 (s e) (s (advance e))) :
    ∀ e, Run (c e) (s e) := by
  have hmultiple : ∀ k e, ∃ t, ioSteps (period * k) (c e) 0 (s e) t := by
    intro k
    induction k with
    | zero => exact fun e => ⟨s e, rfl⟩
    | succ k ih =>
      intro e
      obtain ⟨t, ht⟩ := ih (advance e)
      refine ⟨t, ?_⟩
      rw [Nat.mul_succ, Nat.add_comm]
      apply (ioSteps_add period (period * k) (c e) 0 (s e) t).mpr
      refine ⟨s (advance e), hperiod e, ?_⟩
      simp only [Nat.zero_add]
      rw [ioSteps_shift]
      simpa only [← hshift] using ht
  intro e k
  obtain ⟨t, ht⟩ := hmultiple (k + 1) e
  have hle : k ≤ period * (k + 1) :=
    (Nat.le_succ k).trans (by simpa using Nat.mul_le_mul_right (k + 1) hp)
  exact ioSteps_prefix hle ht

end Cslib.Computability.GameOfLife
