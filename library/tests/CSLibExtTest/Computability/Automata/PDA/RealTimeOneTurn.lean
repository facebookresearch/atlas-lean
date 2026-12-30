/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.PDA.RealTimeOneTurn

@[expose] public section

/-!
# Tests for real-time one-turn deterministic pushdown automata
-/

set_option autoImplicit false

open Cslib.Automata Cslib.Automata.RealTimeOneTurn

namespace CSLibExtTest.Computability.Automata.PDA.RealTimeOneTurn

/-- A single-state automaton over the one letter `0` with the one stack symbol `0`: it reads `0`
and leaves its stack, the bottom symbol `0`, as it is. It accepts the words `0ⁿ`. -/
def zeros : EncodedPDA where
  numStates := 1
  numLetters := 1
  numStackSymbols := 1
  trans := [(((0, some 0), 0), (0, [0]))]
  start := 0
  startStack := 0
  final := [0]

/-- The only move of `zeros` reads `0` in state `0` with top symbol `0` and pushes `[0]`. -/
theorem mem_step_zeros {q q' : ℕ} {a : Option ℕ} {γ : ℕ} {u : List ℕ}
    (h : (q', u) ∈ zeros.toPDA.step q a γ) : q = 0 ∧ a = some 0 ∧ γ = 0 ∧ q' = 0 ∧ u = [0] := by
  simp only [EncodedPDA.toPDA, zeros, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
  obtain ⟨e, ⟨rfl, hkey⟩, hy⟩ := h
  simp only [Prod.mk.injEq] at hkey hy
  obtain ⟨⟨hq, ha⟩, hγ⟩ := hkey
  obtain ⟨rfl, rfl⟩ := hy
  exact ⟨hq.symm, ha.symm, hγ.symm, rfl, rfl⟩

/-- Every step of `zeros` keeps the stack, so its height stays the same. -/
theorem step_zeros {c c' : PDA.Config ℕ ℕ ℕ} (h : PDA.Step zeros.toPDA c c') :
    c'.stack.length = c.stack.length := by
  cases h with
  | epsilon h => exact absurd (mem_step_zeros h).2.1 (by simp)
  | consume h =>
    obtain ⟨-, -, -, -, rfl⟩ := mem_step_zeros h
    simp

/-- Every computation of `zeros` is an upstroke. -/
theorem upstroke_of_derives {c c' : PDA.Config ℕ ℕ ℕ} (h : zeros.toPDA.Derives c c') :
    Upstroke zeros.toPDA c c' := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hstep, (step_zeros hstep).ge⟩

/-- `zeros` encodes a real-time one-turn deterministic pushdown automaton. -/
example : zeros.IsRealTimeOneTurnDPDA := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q γ
    simp [EncodedPDA.toPDA, zeros]
  · intro q γ
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    exact absurd (mem_step_zeros (q' := x.1) (u := x.2) hx).2.1 (by simp)
  · intro q a γ
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨-, -, -, hx₁, hx₂⟩ := mem_step_zeros (q' := x.1) (u := x.2) hx
    obtain ⟨-, -, -, hy₁, hy₂⟩ := mem_step_zeros (q' := y.1) (u := y.2) hy
    exact Prod.ext (hx₁.trans hy₁.symm) (hx₂.trans hy₂.symm)
  · intro q γ hne a
    obtain ⟨x, hx⟩ := hne
    exact absurd (mem_step_zeros (q' := x.1) (u := x.2) hx).2.1 (by simp)
  · intro q q' a γ u h _
    obtain ⟨-, -, rfl, -, rfl⟩ := mem_step_zeros h
    exact ⟨rfl, by simp, rfl⟩
  · intro w c hc _ _
    exact ⟨c, upstroke_of_derives hc, .refl⟩

/-- `0 0` is accepted: reading it leaves `zeros` in its final state `0`. -/
example : [0, 0] ∈ zeros.language :=
  ⟨⟨0, [], [0]⟩,
    .head (.consume (q' := 0) (pushed := [0]) (by decide))
      (.head (.consume (q' := 0) (pushed := [0]) (by decide)) .refl),
    rfl, by simp [zeros]⟩

/-- `1` is not accepted: `zeros` has no move on the letter `1`. -/
example : [1] ∉ zeros.language := by
  rintro ⟨c, hc, hin, -⟩
  rcases Relation.ReflTransGen.cases_head hc with rfl | ⟨c', hstep, -⟩
  · simp [PDA.initConfig] at hin
  · cases hstep with
    | epsilon h => exact absurd (mem_step_zeros h).2.1 (by simp)
    | consume h => exact absurd (mem_step_zeros h).2.1 (by simp)

/-- An encoding with an `ε`-move is not real-time, so it is not valid. -/
example : ¬({ zeros with trans := (((0, none), 0), (0, [0])) :: zeros.trans } :
    EncodedPDA).IsRealTimeOneTurnDPDA := fun h => by
  have := h.2.2.2.2.2.1 0 0
  simp [EncodedPDA.toPDA] at this

/-- An encoding without a move for some state, letter and top symbol is not valid. -/
example : ¬({ zeros with numLetters := 2 } : EncodedPDA).IsRealTimeOneTurnDPDA := fun h => by
  obtain ⟨x, hx⟩ := h.2.2.2.2.1 0 (by decide) 1 (by decide) 0 (by decide)
  exact absurd (mem_step_zeros (q' := x.1) (u := x.2) hx).2.1 (by simp)

/-- An encoding whose move pushes the bottom symbol above another symbol does not have it as a
bottom symbol. -/
example : ¬IsBottomSymbol ({ zeros with trans := [(((0, some 0), 0), (0, [0, 1]))] } :
    EncodedPDA).toPDA := fun h => by
  have := h 0 0 (some 0) 0 [0, 1] (by simp [EncodedPDA.toPDA]) (by simp [EncodedPDA.toPDA, zeros])
  simp [EncodedPDA.toPDA, zeros] at this

/-- A two-state automaton that, in state `0` with the bottom symbol `0` on top, pushes a `1` on
input `0`, and in state `0` with `1` on top pops it on input `1` and moves to state `1`. -/
def countUp : EncodedPDA where
  numStates := 2
  numLetters := 2
  numStackSymbols := 2
  trans := [(((0, some 0), 0), (0, [1, 0])), (((0, some 1), 1), (1, []))]
  start := 0
  startStack := 0
  final := [1]

/-- A single step of `countUp` that pushes is an upstroke. -/
example : Upstroke countUp.toPDA ⟨0, [0, 1], [0]⟩ ⟨0, [1], [1, 0]⟩ :=
  .single ⟨.consume (q' := 0) (pushed := [1, 0]) (by decide), by decide⟩

/-- A single step of `countUp` that pops is a downstroke. -/
example : Downstroke countUp.toPDA ⟨0, [1], [1, 0]⟩ ⟨1, [], [0]⟩ :=
  .single ⟨.consume (q' := 1) (pushed := []) (by decide), by decide⟩

end CSLibExtTest.Computability.Automata.PDA.RealTimeOneTurn
