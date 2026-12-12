/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.ExternalMemory.RedBluePebbleGame
import Mathlib.Tactic.FinCases

/-!
# Tests for the Hong–Kung red–blue pebble game

Three small DAGs: a single vertex (an input and an output), the chain `0 → 1` and the join
`0, 1 → 2` of two inputs into one output. For the join, `minIO join 3 = 3` (every complete
calculation reads both inputs and writes the output, and `input 0, input 1, compute 2, output 2`
has I/O cost `3`) and `minIO join 2 = ⊤` (with two red pebbles the vertex `2` is never computed, so
there is no complete calculation).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGameTests

open Cslib.Algorithms.Lean.Parallel.Brent
open Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGame

/-- One vertex. -/
def single : Dag 1 := ⟨fun _ => [], by decide⟩

/-- The chain `0 → 1`. -/
def chain : Dag 2 := ⟨fun v => if v.val = 0 then [] else [0], by decide⟩

/-- The join `0, 1 → 2`. -/
def join : Dag 3 := ⟨fun v => if v.val = 2 then [0, 1] else [], by decide⟩

-- Inputs and outputs.
example : IsInput single 0 ∧ IsOutput single 0 := by decide
example : IsInput chain 0 ∧ ¬ IsOutput chain 0 ∧ ¬ IsInput chain 1 ∧ IsOutput chain 1 := by decide
example : IsInput join 0 ∧ IsInput join 1 ∧ ¬ IsInput join 2 ∧ IsOutput join 2 ∧
    ¬ IsOutput join 0 := by decide

-- The capacity assumption: `S` exceeds every in-degree.
example : inDegree join 2 = 2 := by decide
example : CapacityOK join 3 := by decide
example : ¬ CapacityOK join 2 := by decide

-- Initially the inputs hold blue pebbles and nothing else holds a pebble.
example : initial join = ⟨∅, {0, 1}⟩ := by decide

/-- The calculation `input 0, input 1, compute 2, output 2` of the join with three red pebbles. -/
def joinMoves : List (Move 3) := [.input 0, .input 1, .compute 2, .output 2]

theorem joinMoves_complete : IsComplete join 3 joinMoves :=
  ⟨_,
    .cons (Step.input (by decide) (by decide))
      (.cons (Step.input (by decide) (by decide))
        (.cons (Step.compute (by decide) (by decide) (by decide))
          (.cons (Step.output (by decide)) .nil))),
    by decide⟩

-- Its I/O cost counts the two reads and the write, not the compute.
example : ioCost joinMoves = 3 := by decide

-- So the minimum I/O complexity of the join with three red pebbles is at most `3`.
example : minIO join 3 ≤ 3 := minIO_le joinMoves_complete

-- Computing the vertex `2` of the join needs both predecessors red: three red pebbles.
theorem three_le_card_insert (R : Finset (Fin 3)) (h0 : 0 ∈ R) (h1 : 1 ∈ R) :
    3 ≤ (insert 2 R).card := by
  have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆ insert 2 R := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [h0, h1]
  have := Finset.card_le_card hsub
  have h3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  omega

-- The invariant of the join with two red pebbles: the vertex `2` never holds a pebble, since to
-- compute it its two predecessors and itself would need three red pebbles.
theorem join_two_invariant {ms : List (Move 3)} {c c' : Config 3} (h : Run join 2 ms c c')
    (hc : 2 ∉ c.red ∧ 2 ∉ c.blue) : 2 ∉ c'.red ∧ 2 ∉ c'.blue := by
  induction h with
  | nil => exact hc
  | cons hs _ ih =>
    apply ih
    cases hs with
    | input hv _ =>
      refine ⟨?_, hc.2⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hc.2 (h ▸ hv), hc.1⟩
    | output hv =>
      refine ⟨hc.1, ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hc.1 (h ▸ hv), hc.2⟩
    | compute hv hp hS =>
      exfalso
      have hv2 : ∀ v : Fin 3, ¬ IsInput join v → v = 2 := by decide
      obtain rfl := hv2 _ hv
      have := three_le_card_insert _ (hp 0 (by decide)) (hp 1 (by decide))
      omega
    | deleteRed =>
      exact ⟨fun h => hc.1 (Finset.mem_of_mem_erase h), hc.2⟩
    | deleteBlue =>
      exact ⟨hc.1, fun h => hc.2 (Finset.mem_of_mem_erase h)⟩

-- With two red pebbles the join has no complete calculation, so its minimum I/O complexity is `⊤`.
theorem not_isComplete_join_two (ms : List (Move 3)) : ¬ IsComplete join 2 ms := by
  rintro ⟨c, hr, hb⟩
  have h2 : (2 : Fin 3) ∈ c.blue := hb 2 (by decide)
  exact (join_two_invariant hr (by decide)).2 h2

example : minIO join 2 = ⊤ :=
  iInf₂_eq_top.2 fun ms h => absurd h (not_isComplete_join_two ms)

-- A step of any move, read at the inputs `0` and `1` and at the vertex `2` of the join.
theorem join_step_input {m : Move 3} {c c1 : Config 3} (hs : Step join 3 m c c1) {w : Fin 3}
    (hw : IsInput join w) (h : w ∈ c1.red) : w ∈ c.red ∨ m = Move.input w := by
  cases hs with
  | @input c v hv hS =>
    rcases Finset.mem_insert.1 h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl h
  | output => exact Or.inl h
  | @compute c v hv hp hS =>
    rcases Finset.mem_insert.1 h with rfl | h
    · exact absurd hw hv
    · exact Or.inl h
  | deleteRed => exact Or.inl (Finset.mem_of_mem_erase h)
  | deleteBlue => exact Or.inl h

theorem join_step_two {m : Move 3} {c c1 : Config 3} (hs : Step join 3 m c c1)
    (h : 2 ∈ c1.red ∨ 2 ∈ c1.blue) :
    (2 ∈ c.red ∨ 2 ∈ c.blue) ∨ (0 ∈ c.red ∧ 1 ∈ c.red) := by
  cases hs with
  | @input c v hv hS =>
    rcases h with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact Or.inl (Or.inr hv)
      · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | @output c v hv =>
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact Or.inl (Or.inl hv)
      · exact Or.inl (Or.inr h)
  | @compute c v hv hp hS =>
    rcases h with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact Or.inr ⟨hp 0 (by decide), hp 1 (by decide)⟩
      · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | deleteRed =>
    rcases h with h | h
    · exact Or.inl (Or.inl (Finset.mem_of_mem_erase h))
    · exact Or.inl (Or.inr h)
  | deleteBlue =>
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Finset.mem_of_mem_erase h))

-- In a run of the join with three red pebbles, a pebble on vertex `2` at the end means that it
-- was there at the start, or that both inputs were read.
theorem join_lower {ms : List (Move 3)} {c c' : Config 3} (h : Run join 3 ms c c')
    (h2 : 2 ∈ c'.red ∨ 2 ∈ c'.blue) :
    (2 ∈ c.red ∨ 2 ∈ c.blue) ∨
      ((0 ∈ c.red ∨ Move.input 0 ∈ ms) ∧ (1 ∈ c.red ∨ Move.input 1 ∈ ms)) := by
  induction h with
  | nil => exact Or.inl h2
  | @cons m ms c c1 c'' hs hr ih =>
    rcases ih h2 with h1 | ⟨a, b⟩
    · rcases join_step_two hs h1 with h | ⟨h0, h1⟩
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h0, Or.inl h1⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rcases a with a | a
        · rcases join_step_input hs (w := 0) (by decide) a with h | h
          · exact Or.inl h
          · exact Or.inr (h ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ a)
      · rcases b with b | b
        · rcases join_step_input hs (w := 1) (by decide) b with h | h
          · exact Or.inl h
          · exact Or.inr (h ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ b)

-- Every complete calculation of the join with three red pebbles reads both inputs and writes the
-- output, so it costs at least `3`.
theorem three_le_ioCost {ms : List (Move 3)} (h : IsComplete join 3 ms) : 3 ≤ ioCost ms := by
  have hout : Move.output 2 ∈ ms := output_mem_of_isComplete h (by decide) (by decide)
  obtain ⟨c, hr, hb⟩ := h
  have h2 : (2 : Fin 3) ∈ c.blue := hb 2 (by decide)
  rcases join_lower hr (Or.inr h2) with h | ⟨a, b⟩
  · exact absurd h (by decide)
  · have a' : Move.input 0 ∈ ms := a.resolve_left (by decide)
    have b' : Move.input 1 ∈ ms := b.resolve_left (by decide)
    have hsub : ({Move.input 0, .input 1, .output 2} : Finset (Move 3)) ⊆
        (ms.filter Move.isIO).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [List.mem_toFinset, List.mem_filter]
      rcases hx with rfl | rfl | rfl
      · exact ⟨a', rfl⟩
      · exact ⟨b', rfl⟩
      · exact ⟨hout, rfl⟩
    have h3 : ({Move.input 0, .input 1, .output 2} : Finset (Move 3)).card = 3 := by decide
    have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [h3] at this
    exact this

-- With three red pebbles the minimum I/O complexity of the join is exactly `3`.
example : minIO join 3 = 3 := by
  refine le_antisymm ((minIO_le joinMoves_complete).trans
    (by exact_mod_cast (by decide : ioCost joinMoves ≤ 3))) (le_iInf₂ fun ms h => ?_)
  exact_mod_cast three_le_ioCost h

-- With two red pebbles the vertex `2` cannot be computed from its two predecessors.
example (c : Config 3) (h : Step join 2 (.compute 2) ⟨{0, 1}, {0, 1}⟩ c) : False := by
  cases h with
  | compute _ _ hS => exact absurd hS (by decide)

-- Recomputation is allowed: delete the red pebble on `2`, then compute it again.
example : ∃ c, Run join 3 [.input 0, .input 1, .compute 2, .deleteRed 2, .compute 2]
    (initial join) c :=
  ⟨_,
    .cons (Step.input (by decide) (by decide))
      (.cons (Step.input (by decide) (by decide))
        (.cons (Step.compute (by decide) (by decide) (by decide))
          (.cons (Step.deleteRed (by decide))
            (.cons (Step.compute (by decide) (by decide) (by decide)) .nil))))⟩

-- Every complete calculation of the join writes the output (a non-input output).
example (ms : List (Move 3)) (h : IsComplete join 3 ms) : Move.output 2 ∈ ms :=
  output_mem_of_isComplete h (by decide) (by decide)

-- The capacity invariant: at most three vertices hold a red pebble along any run.
example (ms : List (Move 3)) (c : Config 3) (h : Run join 3 ms (initial join) c) :
    c.red.card ≤ 3 :=
  card_red_le_of_run_initial h

-- A DAG with one vertex is complete from the start: the minimum I/O complexity is `0`.
example : minIO single 1 = 0 := by
  have h : IsComplete single 1 [] := ⟨initial single, .nil, by decide⟩
  exact le_antisymm ((minIO_le h).trans (by simp [ioCost])) bot_le

-- The minimum I/O complexity is finite when the capacity assumption holds.
example : minIO join 3 < ⊤ := minIO_lt_top (by decide)

end Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGameTests
