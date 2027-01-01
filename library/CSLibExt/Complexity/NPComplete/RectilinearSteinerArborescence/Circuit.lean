/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Patches
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic
import Mathlib.Data.List.Perm.Basic

/-!
# Rows of signed square gates

A gate specifies a square index, a transposition flag and sign changes on the external ports. In
a matching labeling, adjacent active ports share one logical bit. Absent ports carry `none`,
including both sides of a seam between blank gates. An active port can carry `false`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic

/-- A square index, a transposition bit and a mask of port sign changes. -/
abbrev Gate := ℕ × Bool × ℕ

/-- An absent connection or a connection carrying one Boolean value. -/
abbrev Port := Option Bool

/-- The ordered vertical ports across a horizontal boundary. -/
abbrev Stripe := List Port

/-- Gates ordered from left to right. -/
abbrev Row := List Gate

/-- Rows ordered from top to bottom. -/
abbrev Sheet := List Row

/-- The west, south, east and north ports of a gate. -/
structure Pins where
  w : Port
  s : Port
  e : Port
  n : Port
  deriving DecidableEq

/-- Read the active ports of a patch code, exchanging the axes when `flip` is set and applying
the sign mask in the resulting orientation. -/
def pins (g : Patch) (flip : Bool) (mask k : ℕ) : Pins :=
  let pick (i j : ℕ) (valid : Bool) := if valid then some (k.testBit i ^^ mask.testBit j) else none
  if flip then
    ⟨pick 1 0 (g.south < g.width), pick 0 1 (g.west < g.height),
     pick 3 2 (g.north < g.width), pick 2 3 (g.east < g.height)⟩
  else
    ⟨pick 0 0 (g.west < g.height), pick 1 1 (g.south < g.width),
     pick 2 2 (g.east < g.height), pick 3 3 (g.north < g.width)⟩

/-- Enumerate signed port profiles from the indexed square's codes, using a single all-absent
profile for an unknown index. -/
def choices (t : Gate) : List Pins :=
  match Patch.squares[t.1]? with
  | none => [⟨none, none, none, none⟩]
  | some g => g.codes.map (pins g t.2.1 t.2.2)

/-- Sweep from the left boundary toward the right, reading the top stripe. -/
def row : Row → Port → Stripe → List (Port × Stripe)
  | [], w, [] => [(w, [])]
  | t :: ts, w, a :: as => (choices t).flatMap fun p =>
    if p.w == w && p.n == a then (row ts p.e as).map fun q => (q.1, p.s :: q.2)
    else []
  | _, _, _ => []

/-- Bottom stripes produced from the given top stripe with both side ports absent. -/
def closed (ts : Row) (top : Stripe) : List Stripe :=
  (row ts none top).flatMap fun p => if p.1.isNone then [p.2] else []

/-- Propagate a stripe through every row with closed sides, listing all resulting stripes. -/
def sweep : Sheet → Stripe → List Stripe
  | [], top => [top]
  | r :: sheet, top => (closed r top).flatMap (sweep sheet)

/-- A stripe of `r` absent ports. -/
def blanks (r : ℕ) : Stripe := List.replicate r none

/-- Turn a word into live ports with `a` absent ports on the left and `b` on the right. -/
def pad (a b : ℕ) (x : Word) : Stripe := blanks a ++ x.map some ++ blanks b

/-- A gate with no active ports. -/
def blank : Gate := (8, false, 0)

/-- A vertical connection preserving its input bit. -/
def straight : Gate := (5, true, 0)

/-- A bend joining the north and east ports. -/
def bendNE : Gate := (1, false, 4)

/-- A bend joining the north and west ports. -/
def bendNW : Gate := (4, false, 1)

/-- A bend joining the south and east ports. -/
def bendSE : Gate := (4, true, 2)

/-- A bend joining the south and west ports. -/
def bendSW : Gate := (0, false, 1)

/-- The row of signed gates assigned to a primitive operation. -/
def Op.gates : Op → Row
  | .inv => [(5, true, 2)]
  | .cup => [bendSE, bendSW]
  | .cap => [bendNE, bendNW]
  | .fork => [bendSE, (3, false, 10), bendSW]
  | .tie => [bendNE, (3, false, 12), bendSW]
  | .sub => [bendNE, (2, true, 1)]
  | .rsub => [bendNE, (2, true, 8)]
  | .split => [bendSE, (2, true, 8)]
  | .one => [bendNE, (2, true, 0)]
  | .start => [(6, true, 2)]
  | .stop => [(7, true, 8)]

/-- Number of unused columns before the operation's input tracks. -/
def Op.lead : Op → ℕ
  | .fork | .split => 1
  | _ => 0

/-- Number of unused columns before the operation's output tracks. -/
def Op.follow : Op → ℕ
  | .tie | .sub | .rsub | .one => 1
  | _ => 0

/-- Pad the word at the input offset with trailing blanks computed from the gate count and
arity. -/
def Op.inPins (op : Op) (x : Word) := pad op.lead (op.gates.length - op.lead - op.arity) x

/-- Pad the word at the output offset with trailing blanks computed from the gate count and
output size. -/
def Op.outPins (op : Op) (x : Word) := pad op.follow (op.gates.length - op.follow - op.out) x

/-- For an input of the operation's arity and no west port, the gate row produces exactly the
padded results of the operation up to permutation, each with no east port. -/
theorem primitive (op : Op) (x : Word) (hx : x.length = op.arity) :
    (row op.gates none (op.inPins x)).Perm
      ((op.apply x).map fun y => (none, op.outPins y)) := by
  have h : x.length ≤ 2 := hx.le.trans (by cases op <;> decide)
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, x⟩⟩⟩
  · cases op <;> first | contradiction | decide +kernel
  · cases op <;> cases a <;> first | contradiction | decide +kernel
  · cases op <;> cases a <;> cases b <;> first | contradiction | decide +kernel
  · simp at h

/-- With the west port absent and only the left input live, the two bends move its bit right and
leave the east port absent, with no other result. -/
theorem rightSlide (x : Bool) :
    row [bendNE, bendSW] none [some x, none] = [(none, [none, some x])] := by
  cases x <;> decide +kernel

/-- With the west port absent and only the right input live, the two bends move its bit left and
leave the east port absent, with no other result. -/
theorem leftSlide (x : Bool) :
    row [bendSE, bendNW] none [none, some x] = [(none, [some x, none])] := by
  cases x <;> decide +kernel

/-- Given no west port, a straight gate for a live input or a blank gate for an absent one
returns exactly that input and no east port. -/
theorem pass (x : Port) :
    row [if x.isSome then straight else blank] none [x] = [(none, [x])] := by
  rcases x with _ | (_ | _) <;> decide +kernel

/-- If the first stripe has the length of the first row, scanning concatenated rows and stripes
passes each first east port to the second scan and concatenates the two bottom stripes. -/
theorem row_append (r t : Row) (w : Port) (a b : Stripe) (h : a.length = r.length) :
    row (r ++ t) w (a ++ b) =
      (row r w a).flatMap fun q => (row t q.1 b).map fun p => (p.1, q.2 ++ p.2) := by
  induction r generalizing w a with
  | nil =>
    have ha : a = [] := List.length_eq_zero_iff.mp h
    subst a
    simp [row]
  | cons g r ih =>
    cases a with
    | nil => simp at h
    | cons x a =>
      have hl := Nat.succ.inj h
      simp only [List.cons_append, row, List.flatMap_assoc]
      refine List.flatMap_congr fun p _ => ?_
      split
      · rw [ih _ _ hl, List.map_flatMap, List.flatMap_map]
        simp only [List.map_map, Function.comp_def, List.cons_append]
      · rfl

/-- Sweeping two successive sheets lists the results of the second sweep for each outcome of the
first. -/
theorem sweep_append (S T : Sheet) (x : Stripe) :
    sweep (S ++ T) x = (sweep S x).flatMap (sweep T) := by
  induction S generalizing x with
  | nil => simp [sweep]
  | cons r S ih =>
    rw [List.cons_append, sweep, sweep, List.flatMap_assoc]
    exact congrArg (fun f : Stripe → List Stripe => (closed r x).flatMap f) (funext ih)

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic
