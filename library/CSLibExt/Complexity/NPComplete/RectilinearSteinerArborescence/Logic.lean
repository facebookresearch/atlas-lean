/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-!
# Ordered programs with paired Boolean lanes

Each instruction replaces a consecutive interval of tracks, preserving the order of the
others. Thus a change in lane order is a circuit, not an implicit wire crossing. A lane
consists of two equal bits. This lets a gate of even valence duplicate a lane, and lets
the two halves of a NAND circuit consume the two copies of each input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic

/-- A finite sequence of Boolean track values. -/
abbrev Word := List Bool

/-- Instructions of arity at most four. The two subtraction instructions are oriented
versions of the relation `a = b + c` with all three entries Boolean. -/
inductive Op where
  | inv | cup | cap | fork | tie | sub | rsub | split | one | start | stop
  deriving DecidableEq, Repr

namespace Op

/-- Number of consecutive tracks read by an instruction. -/
def arity : Op → ℕ
  | .cup | .start => 0
  | .inv | .fork | .split | .stop => 1
  | _ => 2

/-- Number of tracks in a successful output of the operation. -/
def out : Op → ℕ
  | .cap | .stop => 0
  | .fork => 3
  | .cup | .tie | .split => 2
  | _ => 1

/-- List all permitted output words for this operation and input, returning no words when the
input has the wrong arity. -/
def apply : Op → Word → List Word
  | .inv, [x] => [[!x]]
  | .cup, [] => [[false, false], [true, true]]
  | .cap, [x, y] => if x == y then [[]] else []
  | .fork, [x] => [[x, x, x]]
  | .tie, [x, y] => if x == y then [[!x, !x]] else []
  | .sub, [x, y] | .rsub, [y, x] => if !x && y then [] else [[x && !y]]
  | .split, [false] => [[false, false]]
  | .split, [true] => [[true, false], [false, true]]
  | .one, [x, y] => if x && y then [] else [[!(x || y)]]
  | .start, [] => [[false]]
  | .stop, [true] => [[]]
  | _, _ => []

end Op

/-- An operation paired with the zero-based position of its first input track. -/
abbrev Instr := ℕ × Op

/-- Instructions in execution order. -/
abbrev Program := List Instr

/-- Apply an instruction to its selected slice and splice each possible output between the
unchanged prefix and suffix. -/
def replace (i : Instr) (w : Word) : List Word :=
  (i.2.apply ((w.drop i.1).take i.2.arity)).map fun u =>
    w.take i.1 ++ u ++ w.drop (i.1 + i.2.arity)

/-- Enumerate all results of executing the instructions in order, retaining multiplicities. -/
def run : Program → Word → List Word
  | [], w => [w]
  | i :: p, w => (replace i w).flatMap (run p)

/-- Starting with `n` tracks, check that each instruction fits its input slice, that the track
count never exceeds `lim`, and that the final count is `m`. -/
def fits (lim : ℕ) : Program → ℕ → ℕ → Bool
  | [], n, m => n == m && decide (n ≤ lim)
  | i :: p, n, m => decide (n ≤ lim) && decide (i.1 + i.2.arity ≤ n) &&
      fits lim p (n - i.2.arity + i.2.out) m

/-- A logical bit represented by two equal tracks. -/
def lane (x : Bool) : Word := [x, x]

/-- Add `n` to every instruction position, preserving the operations and their order. -/
def shift (n : ℕ) (p : Program) : Program := p.map fun i => (n + i.1, i.2)

/-- Insert the two ends of an arbitrary equal pair `d,d` between the input copies.
The next three tests give `x = d + e`, `y = d + f` and `e + f + t = 1`.
The splits and cap impose `x = a + b`, `y = c + a'` and `b + t + c = 1`.
The tie enforces `a = a'` and returns the complement twice. -/
def nand : Program :=
  [(2, .cup), (1, .sub), (2, .rsub), (1, .one), (0, .split), (3, .split),
    (1, .one), (1, .cap), (0, .tie)]

/-- Fork the second track of a lane into three copies. -/
def dup : Program := [(1, .fork)]

/-- Combine four NAND programs with duplications to compute exclusive-or on two lanes. -/
def xor : Program :=
  dup ++ shift 4 dup ++ shift 2 nand ++ shift 2 dup ++ nand ++ shift 2 nand ++ nand

/-- Duplicate the right lane and replace the left lane by the exclusive-or of the two. -/
def updateLeft : Program := shift 2 dup ++ xor

/-- Duplicate the left lane and replace the right lane by the exclusive-or of the two. -/
def updateRight : Program := dup ++ shift 2 xor

/-- Exchange two lanes by three alternating exclusive-or updates. -/
def swap : Program := updateLeft ++ updateRight ++ updateLeft

/-- Negate both tracks of the first lane. -/
def invert : Program := [(0, .inv), (1, .inv)]

/-- Update the accumulator with the positive or negative literal of the second lane, then
exchange the lanes. -/
def literal (positive : Bool) : Program :=
  shift 2 dup ++ invert ++ (if positive then shift 2 invert else []) ++ nand ++ swap

/-- Select the positive literal program if `pos` is set, the negative one if only `neg` is set,
and a swap otherwise. -/
def tile (pos neg : Bool) : Program :=
  if pos then literal true else if neg then literal false else swap

/-- Each flag pair gives a program fitting four input and four output tracks with limit twelve.
For every `a` and `x` the only result on their two lanes is the lane for `x` followed by the
updated accumulator lane. The update disjoins `a` with `x` if `pos` is set, with `!x` if only
`neg` is set, and with false otherwise. -/
theorem tile_spec (pos neg : Bool) : fits 12 (tile pos neg) 4 4 = true ∧ ∀ a x : Bool,
    run (tile pos neg) (lane a ++ lane x) =
      [lane x ++ lane (a || (if pos then x else neg && !x))] := by
  cases pos <;> cases neg <;> decide +kernel

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Logic
