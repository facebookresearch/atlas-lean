/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Chip

/-!
# Checking a program of deterministic rows

The evaluator works with compact lists of bits. A blank slot consumes no
input and produces no output. Each row also carries physical column lists,
which must agree at every seam. This separates the finite calculation of
a word from the coordinates of the individual gates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Patch

/-- Input and output word lengths are fixed by the exposed columns. -/
public theorem Patch.Rel.lengths {p : Patch} {m : Mode} {x y : List Bool}
    (h : p.Rel m x y) : x.length = p.ins.length ∧ y.length = p.outs.length := by
  obtain ⟨v, _, rfl, rfl⟩ := h
  simp [bits]

namespace Program

@[expose] public section

/-- A row of chips placed from left to right. -/
def row : List Chip → Patch
  | [] => ⟨0, 12, [], [], [], []⟩
  | c :: cs => c.layout.beside (row cs)

/-- A program is given by its bottom row and a list of rows above it,
in execution order. -/
def grid (last : List Chip) : List (List Chip) → Patch
  | [] => row last
  | r :: rs => (row r).stack (grid last rs)

/-- Chips admitted in a deterministic row. Sources, sinks and resets
are used separately, outside these rows. -/
def core : Chip → Bool
  | .blank | .wire | .left | .right | .fork | .nand => true
  | _ => false

/-- Check the instruction set, matching widths and the full interface
at each seam. -/
def check (last : List Chip) : List (List Chip) → Bool
  | [] => last.all core
  | r :: rs => r.all core && ((row r).w == (grid last rs).w) &&
    ((row r).outs == (grid last rs).ins) && check last rs

/-- Evaluate a deterministic chip on its entire input word. -/
def applyChip (m : Mode) : Chip → List Bool → Option (List Bool)
  | .blank, [] => some []
  | .wire, [a] | .left, [a] | .right, [a] => some [a]
  | .fork, [a] => some [a, a]
  | .nand, [a, b] =>
    if m = .logic then some [!(a && b)] else if a = b then some [a] else none
  | _, _ => none

/-- Evaluate a row by splitting off each chip's input in turn. -/
def eval (m : Mode) : List Chip → List Bool → Option (List Bool)
  | [], x => if x = [] then some [] else none
  | c :: cs, x => do
    let n := c.layout.ins.length
    let a ← applyChip m c (x.take n)
    let b ← eval m cs (x.drop n)
    return a ++ b

/-- Execute a sequence of rows, including the bottom row. -/
def run (last : List Chip) (m : Mode) : List (List Chip) → List Bool → Option (List Bool)
  | [], x => eval m last x
  | r :: rs, x => (eval m r x).bind (run last m rs)

end

variable {c : Chip} {m : Mode} {x y : List Bool} {r last : List Chip} {rs : List (List Chip)}

/-- Every row has the common chip height. -/
public theorem height (l : List Chip) : (row l).h = 12 := by
  cases l with
  | nil => rfl
  | cons c _ => cases c <;> rfl

private theorem same (c : Chip) (l : List Chip) : c.layout.h = (row l).h := by
  rw [height]
  cases c <;> rfl

/-- Coverage holds for rows including sources and sinks. -/
public theorem covered (l : List Chip) : (row l).Covered := by
  induction l with
  | nil => exact ⟨by constructor <;> decide, by simp [row]⟩
  | cons c l ih => exact c.covered.beside ih (same c l)

/-- The empty row realizes only the empty word. -/
public theorem empty : (row []).Rel m x y ↔ x = [] ∧ y = [] := by
  simp [Patch.Rel, Trace, bits, row, eq_comm]

/-- Split the relation of a row after its first chip. -/
public theorem cons :
    (row (c :: r)).Rel m x y ↔
      ∃ a b d e, x = a ++ b ∧ y = d ++ e ∧ c.rule m a d ∧ (row r).Rel m b e := by
  rw [row, rel_beside c.covered.toValid (covered r).toValid (same _ _)]
  simp only [Chip.rel]

private theorem chip (hc : core c) :
    c.layout.Rel m x y ↔ applyChip m c x = some y := by
  rw [Chip.rel]
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨d, x⟩⟩⟩ <;> cases c <;>
    simp [core, Chip.rule, applyChip] at hc ⊢ <;> try grind
  cases m <;> cases a <;> cases b <;> simp [eq_comm]

private theorem row_eval (hr : r.all core) :
    (row r).Rel m x y ↔ eval m r x = some y := by
  induction r generalizing x y with
  | nil => rw [empty, eval]; split <;> simp_all [eq_comm]
  | cons c r ih =>
    rw [List.all_cons, Bool.and_eq_true] at hr
    rw [row, rel_beside c.covered.toValid (covered r).toValid (same _ _)]
    simp only [eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    constructor
    · rintro ⟨a, b, d, e, rfl, rfl, hd, he⟩
      rw [← hd.lengths.1, List.take_left, List.drop_left]
      exact ⟨d, (chip hr.1).mp hd, e, (ih hr.2).mp he, rfl⟩
    · rintro ⟨d, hd, e, he, rfl⟩
      exact ⟨_, _, _, _, (List.take_append_drop _ _).symm, rfl, (chip hr.1).mpr hd,
        (ih hr.2).mpr he⟩

private theorem propagate (hr : r.all core) (h : (row r).Rel .link x y)
    (b : Bool) (hx : ∀ a ∈ x, a = b) : ∀ a ∈ y, a = b := by
  induction r generalizing x y with
  | nil => rw [(empty.mp h).2]; simp
  | cons c r ih =>
    rw [List.all_cons, Bool.and_eq_true] at hr
    obtain ⟨a, d, e, f, rfl, rfl, he, hf⟩ := cons.mp h
    rw [List.forall_mem_append] at hx ⊢
    refine ⟨?_, ih hr.2 hf hx.2⟩
    have hc := hr.1
    have ha := hx.1
    cases c <;> simp [core, Chip.rule] at hc he <;> grind

/-- Passing the interface checks implies validity and coverage. -/
public theorem grid_covered (h : check last rs) : (grid last rs).Covered := by
  induction rs with
  | nil => exact covered _
  | cons r rs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hr, hw⟩, hi⟩, ht⟩ := h
    exact (covered r).stack (ih ht) hw hi fun ha _ b hx _ => propagate hr ha b hx

/-- On checked programs the evaluator returns exactly the words
realizable in the chosen mode, including failure on invalid inputs. -/
public theorem run_iff (h : check last rs) :
    (grid last rs).Rel m x y ↔ run last m rs x = some y := by
  induction rs generalizing x with
  | nil => exact row_eval h
  | cons r rs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hr, _⟩, hi⟩, ht⟩ := h
    rw [grid, rel_stack (covered _).toValid (grid_covered ht).toValid hi,
      run, Option.bind_eq_some_iff]
    simp only [row_eval hr, ih ht]

end Program

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
