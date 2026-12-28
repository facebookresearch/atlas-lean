/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.CellularAutomaton
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Conway's Game of Life on the infinite plane

Configurations are sets of live sites of the integer plane. Neighbour counts use the eight
distinct Moore offsets, so they are finite even for an infinite configuration. The Boolean
cellular automaton has the same dynamics, with the central site as its first input.

## References

* [M. O. Myreen and M. Carneiro, *Verified compilation into Conway's Game of Life*
  (`gol_rulesScript.sml`, `step_def`; `gol_lemmasScript.sml`,
  `live_adj_eq`)][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife

open scoped Pointwise

-- A site of the unbounded integer plane, in the lattice convention of `CellularAutomaton`.
abbrev Point := Fin 2 → ℤ

/-- A Game of Life configuration, represented by its set of live sites. -/
abbrev State := Set Point

/-- The indexed Moore offsets from `{-1, 0, 1}²`, omitting the origin: increasing second
coordinate, then increasing first coordinate within each row. -/
def neighborOffsets : Fin 8 → Point :=
  ![![-1, -1], ![0, -1], ![1, -1], ![-1, 0], ![1, 0], ![-1, 1], ![0, 1], ![1, 1]]

/-- Distinct Moore offsets represent distinct neighbours. -/
theorem neighborOffsets_injective : Function.Injective neighborOffsets := by
  decide

/-- The origin at index zero, followed by `neighborOffsets` in its specified row order. -/
def mooreOffsets : Fin 9 → Point :=
  ![0, ![-1, -1], ![0, -1], ![1, -1], ![-1, 0], ![1, 0], ![-1, 1], ![0, 1], ![1, 1]]

@[simp] theorem mooreOffsets_zero : mooreOffsets 0 = 0 := rfl

@[simp] theorem mooreOffsets_succ (i : Fin 8) : mooreOffsets i.succ = neighborOffsets i := by
  fin_cases i <;> rfl

/-- The central site and its eight neighbours are distinct. -/
theorem mooreOffsets_injective : Function.Injective mooreOffsets := by
  decide

/-- The number of live neighbours of a site. No finiteness assumption on `s` is needed.

Source: [Myreen and Carneiro, *Verified compilation into Conway's Game of Life*
(`gol_lemmasScript.sml`, `live_adj_eq`)][myreenCarneiro2025GolFormalization]. -/
noncomputable def liveNeighbors (s : State) (p : Point) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin 8 => p + neighborOffsets i ∈ s).card

/-- One simultaneous B3/S23 update of the infinite plane.

Source: [Myreen and Carneiro, *Verified compilation into Conway's Game of Life*
(`gol_rulesScript.sml`, `step_def`)][myreenCarneiro2025GolFormalization]. -/
def step (s : State) : State :=
  {p | liveNeighbors s p = 3 ∨ p ∈ s ∧ liveNeighbors s p = 2}

@[simp] theorem mem_step {s : State} {p : Point} :
    p ∈ step s ↔ liveNeighbors s p = 3 ∨ p ∈ s ∧ liveNeighbors s p = 2 := Iff.rfl

open Classical in
/-- A live site survives with two or three neighbours; a dead site is born with three. -/
theorem mem_step_iff {s : State} {p : Point} :
    p ∈ step s ↔ if p ∈ s then liveNeighbors s p = 2 ∨ liveNeighbors s p = 3
      else liveNeighbors s p = 3 := by
  by_cases h : p ∈ s <;> simp [h, or_comm]

@[simp] theorem liveNeighbors_empty (p : Point) : liveNeighbors ∅ p = 0 := by
  simp [liveNeighbors]

@[simp] theorem step_empty : step ∅ = ∅ := by
  ext p
  simp

/-- Counts agree when the configurations agree at all eight neighbours. -/
theorem liveNeighbors_congr {s t : State} {p : Point}
    (h : ∀ i : Fin 8, p + neighborOffsets i ∈ s ↔ p + neighborOffsets i ∈ t) :
    liveNeighbors s p = liveNeighbors t p := by
  classical
  unfold liveNeighbors
  congr 1
  apply Finset.filter_congr
  intro i _
  exact h i

/-- The next value at a site depends only on its current value and eight neighbours. -/
theorem mem_step_congr {s t : State} {p : Point} (hself : p ∈ s ↔ p ∈ t)
    (hneighbors : ∀ i : Fin 8, p + neighborOffsets i ∈ s ↔ p + neighborOffsets i ∈ t) :
    p ∈ step s ↔ p ∈ step t := by
  simp only [mem_step, liveNeighbors_congr hneighbors, hself]

/-- Count the true entries at indices 1 through 8 of a Boolean Moore-neighbourhood vector;
index zero is excluded. -/
def localCount (v : Fin 9 → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin 8 => v i.succ = true).card

/-- The Boolean B3/S23 rule, with the central site at input zero. -/
def localRule (v : Fin 9 → Bool) : Bool :=
  decide (localCount v = 3 ∨ v 0 = true ∧ localCount v = 2)

/-- The two-dimensional Boolean lattice automaton with the nine offsets `mooreOffsets`
in their specified index order and `localRule` as its rule. -/
def automaton : CellularAutomaton 2 Bool where
  n := 9
  offsets := mooreOffsets
  offsets_injective := mooreOffsets_injective
  localRule := localRule

/-- The live sites of a Boolean cellular-automaton configuration. -/
def alive (c : CellularAutomaton.Configuration 2 Bool) : State := {p | c p = true}

@[simp] theorem mem_alive {c : CellularAutomaton.Configuration 2 Bool} {p : Point} :
    p ∈ alive c ↔ c p = true := Iff.rfl

/-- The set-based neighbour count agrees with the Boolean local count. -/
theorem liveNeighbors_alive (c : CellularAutomaton.Configuration 2 Bool) (p : Point) :
    liveNeighbors (alive c) p = localCount (fun i => c (p + mooreOffsets i)) := by
  simp [liveNeighbors, localCount]

/-- The Boolean cellular automaton and the set-of-live-sites model have identical dynamics. -/
theorem alive_globalTrans (c : CellularAutomaton.Configuration 2 Bool) :
    alive (automaton.globalTrans c) = step (alive c) := by
  ext p
  simp [CellularAutomaton.globalTrans, automaton, localRule, liveNeighbors_alive]

/-- Translation of a configuration by an integer displacement.

This is the additive pointwise action `v +ᵥ s` on sets; `translate_eq_vadd`
connects the predicate presentation used below to Mathlib's standard API. -/
def translate (v : Point) (s : State) : State := {p | p - v ∈ s}

@[simp] theorem mem_translate {v p : Point} {s : State} :
    p ∈ translate v s ↔ p - v ∈ s := Iff.rfl

/-- Configuration translation is Mathlib's additive pointwise action on sets. -/
theorem translate_eq_vadd (v : Point) (s : State) : translate v s = v +ᵥ s := by
  ext p
  rw [mem_translate, Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [sub_eq_add_neg, vadd_eq_add, add_comm]

/-- Translating a configuration preserves its neighbour counts at translated sites. -/
theorem liveNeighbors_translate (v : Point) (s : State) (p : Point) :
    liveNeighbors (translate v s) p = liveNeighbors s (p - v) := by
  classical
  unfold liveNeighbors
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [mem_translate, sub_eq_add_neg]
  rw [add_assoc, add_comm (neighborOffsets i) (-v), ← add_assoc]

/-- Game of Life commutes with translation by every integer displacement. -/
theorem step_translate (v : Point) (s : State) :
    step (translate v s) = translate v (step s) := by
  ext p
  simp [liveNeighbors_translate]

end Cslib.Computability.GameOfLife
